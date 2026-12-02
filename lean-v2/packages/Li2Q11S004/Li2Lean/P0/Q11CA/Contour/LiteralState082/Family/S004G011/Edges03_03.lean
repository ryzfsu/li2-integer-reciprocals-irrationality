/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G011.Coordinates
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
def q11EdgeS004G011082P03U : Rat := ((2123163662692434073071 : Rat) / 1383625306124311051250)
def q11EdgeS004G011082P03LogArgument : Rat := ((5383754523385676448854621087553694967371041 : Rat) / 1914418987747593468665379102462880126562500)
def q11EdgeS004G011082P03AtanArgument : Rat := ((707721220897478024357 : Rat) / 311970544337500000000)
theorem q11EdgeS004G011082P03U_exact : q11EdgeS004G011082X - pinnedEdge 3 = q11EdgeS004G011082P03U := by
  have hBridge1 : q11EdgeS004G011082X = N3.frac (11951717916080513920409) (5534501224497244205000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5534501224497244205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1383625306124311051250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11951717916080513920409 : Int) * 32 - (20 : Int) * 5534501224497244205000) * (1383625306124311051250 : Int) = (2123163662692434073071 : Int) * 5534501224497244205000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G011082X - pinnedEdge 3) = N3.frac (2123163662692434073071) (1383625306124311051250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G011082P03U = N3.frac (2123163662692434073071) (1383625306124311051250) := rfl
  have hInt9 : (1383625306124311051250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1383625306124311051250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2123163662692434073071 : Int) * 1383625306124311051250 = (2123163662692434073071 : Int) * 1383625306124311051250 := rfl
  have hBridge12 : (q11EdgeS004G011082X - pinnedEdge 3) = q11EdgeS004G011082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G011082P03LogArgument_exact : q11EdgeS004G011082P03U ^ 2 + q11EdgeS004G011082Y ^ 2 = q11EdgeS004G011082P03LogArgument := by
  have hBridge1 : q11EdgeS004G011082P03U = N3.frac (2123163662692434073071) (1383625306124311051250) := rfl
  have hInt2 : (1383625306124311051250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1383625306124311051250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1914418987747593468665379102462880126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2123163662692434073071 : Int) * (2123163662692434073071 : Int) * (1914418987747593468665379102462880126562500 : Int) = (4507823938577551969029464837553694967371041 : Int) * 1383625306124311051250 * 1383625306124311051250 := rfl
  have hBridge6 : (q11EdgeS004G011082P03U * q11EdgeS004G011082P03U) = N3.frac (4507823938577551969029464837553694967371041) (1914418987747593468665379102462880126562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P03U ^ 2) = (q11EdgeS004G011082P03U * q11EdgeS004G011082P03U) := pow_two q11EdgeS004G011082P03U
  have hBridge8 : (q11EdgeS004G011082P03U ^ 2) = N3.frac (4507823938577551969029464837553694967371041) (1914418987747593468665379102462880126562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082Y = N3.frac (748729306410000000) (1106900244899448841) := rfl
  have hInt10 : (1106900244899448841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1106900244899448841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1225228152158459819945842625576243281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (748729306410000000 : Int) * (748729306410000000 : Int) * (1225228152158459819945842625576243281 : Int) = (560595574277199667088100000000000000 : Int) * 1106900244899448841 * 1106900244899448841 := rfl
  have hBridge14 : (q11EdgeS004G011082Y * q11EdgeS004G011082Y) = N3.frac (560595574277199667088100000000000000) (1225228152158459819945842625576243281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G011082Y ^ 2) = (q11EdgeS004G011082Y * q11EdgeS004G011082Y) := pow_two q11EdgeS004G011082Y
  have hBridge16 : (q11EdgeS004G011082Y ^ 2) = N3.frac (560595574277199667088100000000000000) (1225228152158459819945842625576243281) := hBridge15.trans hBridge14
  have hInt17 : (1914418987747593468665379102462880126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1225228152158459819945842625576243281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1914418987747593468665379102462880126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((4507823938577551969029464837553694967371041 : Int) * 1225228152158459819945842625576243281 + (560595574277199667088100000000000000 : Int) * 1914418987747593468665379102462880126562500) * (1914418987747593468665379102462880126562500 : Int) = (5383754523385676448854621087553694967371041 : Int) * 1914418987747593468665379102462880126562500 * 1225228152158459819945842625576243281 := rfl
  have hBridge21 : ((q11EdgeS004G011082P03U ^ 2) + (q11EdgeS004G011082Y ^ 2)) = N3.frac (5383754523385676448854621087553694967371041) (1914418987747593468665379102462880126562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G011082P03LogArgument = N3.frac (5383754523385676448854621087553694967371041) (1914418987747593468665379102462880126562500) := rfl
  have hInt23 : (1914418987747593468665379102462880126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1914418987747593468665379102462880126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5383754523385676448854621087553694967371041 : Int) * 1914418987747593468665379102462880126562500 = (5383754523385676448854621087553694967371041 : Int) * 1914418987747593468665379102462880126562500 := rfl
  have hBridge26 : ((q11EdgeS004G011082P03U ^ 2) + (q11EdgeS004G011082Y ^ 2)) = q11EdgeS004G011082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G011082P03AtanArgument_exact : q11EdgeS004G011082P03U / q11EdgeS004G011082Y = q11EdgeS004G011082P03AtanArgument := by
  have hBridge1 : q11EdgeS004G011082P03U = N3.frac (2123163662692434073071) (1383625306124311051250) := rfl
  have hBridge2 : q11EdgeS004G011082Y = N3.frac (748729306410000000) (1106900244899448841) := rfl
  have hInt3 : (1383625306124311051250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1106900244899448841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (311970544337500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (748729306410000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2123163662692434073071 : Int) * 1106900244899448841 * (311970544337500000000 : Int) = (707721220897478024357 : Int) * 1383625306124311051250 * (748729306410000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G011082P03U / q11EdgeS004G011082Y) = N3.frac (707721220897478024357) (311970544337500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G011082P03AtanArgument = N3.frac (707721220897478024357) (311970544337500000000) := rfl
  have hInt10 : (311970544337500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (311970544337500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (707721220897478024357 : Int) * 311970544337500000000 = (707721220897478024357 : Int) * 311970544337500000000 := rfl
  have hBridge13 : (q11EdgeS004G011082P03U / q11EdgeS004G011082Y) = q11EdgeS004G011082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G011082P03LogK : Int := 2
def q11EdgeS004G011082P03LogDown : Rat := ((773015303525 : Rat) / 1099511627776)
def q11EdgeS004G011082P03LogUp : Rat := ((386507651763 : Rat) / 549755813888)
def q11EdgeS004G011082P03LogY : Rat := ((-326496324251 : Rat) / 1872526931301)
theorem q11EdgeS004G011082P03LogK_exact : logRed q11EdgeS004G011082P03LogArgument = q11EdgeS004G011082P03LogK := by
  have hBridge1 : q11EdgeS004G011082P03LogArgument = N3.frac (5383754523385676448854621087553694967371041) (1914418987747593468665379102462880126562500) := rfl
  have hInt2 : (1914418987747593468665379102462880126562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (57031586840988892260412787075321380544061 : Int) * 5383754523385676448854621087553694967371041 + (-160384986565709506284072689107797942985319 : Int) * 1914418987747593468665379102462880126562500 = 1 := rfl
  have hBridge4 : q11EdgeS004G011082P03LogArgument.num = (5383754523385676448854621087553694967371041 : Int) ∧ q11EdgeS004G011082P03LogArgument.den = (1914418987747593468665379102462880126562500 : Nat) := N3.canonical hInt2 (57031586840988892260412787075321380544061) (-160384986565709506284072689107797942985319) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 5383754523385676448854621087553694967371041 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (5383754523385676448854621087553694967371041 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 5383754523385676448854621087553694967371041 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1914418987747593468665379102462880126562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1914418987747593468665379102462880126562500 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1914418987747593468665379102462880126562500 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1914418987747593468665379102462880126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3828837975495186937330758204925760253125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5383754523385676448854621087553694967371041 : Int) * 1 * (3828837975495186937330758204925760253125000 : Int) = (5383754523385676448854621087553694967371041 : Int) * 1914418987747593468665379102462880126562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G011082P03LogArgument / pow2z (1 : Int)) = N3.frac (5383754523385676448854621087553694967371041) (3828837975495186937330758204925760253125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (3828837975495186937330758204925760253125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3828837975495186937330758204925760253124999 rfl
  have hInt41 : (4 : Int) * 3828837975495186937330758204925760253125000 < (5383754523385676448854621087553694967371041 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 835911668176281597240830442958043889613122 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS004G011082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G011082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G011082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 5383754523385676448854621087553694967371041 : Int) - (Nat.log2 1914418987747593468665379102462880126562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS004G011082P03LogArgument (1) he hBridge42
theorem q11EdgeS004G011082P03LogDown_exact : rdn (q11EdgeS004G011082P03LogArgument / pow2z q11EdgeS004G011082P03LogK) = q11EdgeS004G011082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G011082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G011082P03LogK]
  have hBridge8 : pow2z q11EdgeS004G011082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082P03LogArgument = N3.frac (5383754523385676448854621087553694967371041) (1914418987747593468665379102462880126562500) := rfl
  have hInt10 : (1914418987747593468665379102462880126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (7657675950990373874661516409851520506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5383754523385676448854621087553694967371041 : Int) * 1 * (7657675950990373874661516409851520506250000 : Int) = (5383754523385676448854621087553694967371041 : Int) * 1914418987747593468665379102462880126562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G011082P03LogArgument / pow2z q11EdgeS004G011082P03LogK) = N3.frac (5383754523385676448854621087553694967371041) (7657675950990373874661516409851520506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (7657675950990373874661516409851520506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (773015303525 : Int) * 7657675950990373874661516409851520506250000 ≤ (5383754523385676448854621087553694967371041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3271285848309228557717143055907087742384816 rfl
  have hInt18 : (5383754523385676448854621087553694967371041 : Int) * 1099511627776 < ((773015303525 : Int)+1) * 7657675950990373874661516409851520506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4386390102681145316944373353944432763865183 rfl
  have hBridge19 : (rdn (q11EdgeS004G011082P03LogArgument / pow2z q11EdgeS004G011082P03LogK)) = N3.frac (773015303525) 1099511627776 := root129_rdn_cert (773015303525 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G011082P03LogDown = N3.frac (773015303525) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (773015303525 : Int) * 1099511627776 = (773015303525 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G011082P03LogArgument / pow2z q11EdgeS004G011082P03LogK)) = q11EdgeS004G011082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G011082P03LogUp_exact : rup (q11EdgeS004G011082P03LogArgument / pow2z q11EdgeS004G011082P03LogK) = q11EdgeS004G011082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G011082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G011082P03LogK]
  have hBridge8 : pow2z q11EdgeS004G011082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082P03LogArgument = N3.frac (5383754523385676448854621087553694967371041) (1914418987747593468665379102462880126562500) := rfl
  have hInt10 : (1914418987747593468665379102462880126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (7657675950990373874661516409851520506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5383754523385676448854621087553694967371041 : Int) * 1 * (7657675950990373874661516409851520506250000 : Int) = (5383754523385676448854621087553694967371041 : Int) * 1914418987747593468665379102462880126562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G011082P03LogArgument / pow2z q11EdgeS004G011082P03LogK) = N3.frac (5383754523385676448854621087553694967371041) (7657675950990373874661516409851520506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (7657675950990373874661516409851520506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((773015303526 : Int)-1) * 7657675950990373874661516409851520506250000 < (5383754523385676448854621087553694967371041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3271285848309228557717143055907087742384815 rfl
  have hInt18 : (5383754523385676448854621087553694967371041 : Int) * 1099511627776 ≤ (773015303526 : Int) * 7657675950990373874661516409851520506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4386390102681145316944373353944432763865184 rfl
  have hBridge19 : (rup (q11EdgeS004G011082P03LogArgument / pow2z q11EdgeS004G011082P03LogK)) = N3.frac (773015303526) 1099511627776 := root129_rup_cert (773015303526 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G011082P03LogUp = N3.frac (386507651763) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (773015303526 : Int) * 549755813888 = (386507651763 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G011082P03LogArgument / pow2z q11EdgeS004G011082P03LogK)) = q11EdgeS004G011082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G011082P03LogY_exact : logCoordinate q11EdgeS004G011082P03LogDown = q11EdgeS004G011082P03LogY := by
  have hBridge1 : q11EdgeS004G011082P03LogDown = N3.frac (773015303525) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((773015303525 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-326496324251 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G011082P03LogDown - (1 : Rat)) = N3.frac (-326496324251) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((773015303525 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1872526931301 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G011082P03LogDown + (1 : Rat)) = N3.frac (1872526931301) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1872526931301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1872526931301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-326496324251 : Int) * 1099511627776 * (1872526931301 : Int) = (-326496324251 : Int) * 1099511627776 * (1872526931301 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G011082P03LogDown - (1 : Rat)) / (q11EdgeS004G011082P03LogDown + (1 : Rat))) = N3.frac (-326496324251) (1872526931301) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G011082P03LogDown = ((q11EdgeS004G011082P03LogDown - (1 : Rat)) / (q11EdgeS004G011082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G011082P03LogDown = N3.frac (-326496324251) (1872526931301) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G011082P03LogY = N3.frac (-326496324251) (1872526931301) := rfl
  have hInt23 : (1872526931301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1872526931301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-326496324251 : Int) * 1872526931301 = (-326496324251 : Int) * 1872526931301 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G011082P03LogDown = q11EdgeS004G011082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G011082P03LogH0 : Rat := ((7635507347867773812656746032073942170222697062079991742879257239617707278899365179289085407298980235662900958554620075529156 : Rat) / 7557491913936075691932361360155303540201360483669771721353456222650690931369935735029767492458639129355738191711467359805755)
def q11EdgeS004G011082P03LogH1 : Rat := ((731853132205065711160642090078578086379743966437703390190130491915196073267962840637747643168612401 : Rat) / 2155368572051179134547087685678444281606909800530168053878238765932848050351985704950871593908392755)
def q11EdgeS004G011082P03LogH2 : Rat := ((125675050695021848573244672110578686277475319618042271279883262430587638816 : Rat) / 614703096515312189641900823868416735126186349119730193594633840876400779755)
def q11EdgeS004G011082P03LogH3 : Rat := ((5130272506738573504216365116165190394247041093573 : Rat) / 35062207157072803967406957166631572881331791393351)
def q11EdgeS004G011082P03LogH4 : Rat := ((488016380748983541796020 : Rat) / 4285547576991437745453179)
def q11EdgeS004G011082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G011082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G011082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G011082P03LogP1 : Rat := ((106599849749414130711001 : Rat) / 3506357108447539973552601)
def q11EdgeS004G011082P03LogP2 : Rat := ((11363527966597667906139477787023292193782422001 : Rat) / 12294540171960593598960881084403278802544913865201)
def q11EdgeS004G011082P03LogP3 : Rat := ((1211350373862576875444554606722883990689545579351470815243769955133001 : Rat) / 43109048327047867845016421414148706099758523185020039550792503126396937801)
def q11EdgeS004G011082P03LogP4 : Rat := ((129129767847647329087950444784979093104698991545595447542178837098690381472121660573648844001 : Rat) / 151155718039952822422782772761864923645159908089128668713538822545939993141567828658892293598770401)
def q11EdgeS004G011082P03LogP5 : Rat := ((13765213850735933006486814878276783483627852009024665160637540505408493069344038453084353579547477991040035863555001 : Rat) / 530005926431880632940711056426475832689446059893724250588424202627451052329839648950139538432164302578194626431713295363001)
def q11EdgeS004G011082P03LogP6 : Rat := ((1467369728257004769365910393396958331580406455207383234154380557776967661588539093208421904643807980786078667770800380757175320587599266001 : Rat) / 1858390047663748573417246805032855021778434289830267929292508701523115789614662989411196610727455125394574787580804069085168979872397691469862715601)
theorem q11EdgeS004G011082P03LogH6_exact : hsum (q11EdgeS004G011082P03LogY ^ 2) 6 0 = q11EdgeS004G011082P03LogH6 := by
  have hBridge1 : q11EdgeS004G011082P03LogY = N3.frac (-326496324251) (1872526931301) := rfl
  have hInt2 : (1872526931301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1872526931301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3506357108447539973552601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-326496324251 : Int) * (-326496324251 : Int) * (3506357108447539973552601 : Int) = (106599849749414130711001 : Int) * 1872526931301 * 1872526931301 := rfl
  have hBridge6 : (q11EdgeS004G011082P03LogY * q11EdgeS004G011082P03LogY) = N3.frac (106599849749414130711001) (3506357108447539973552601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P03LogY ^ 2) = (q11EdgeS004G011082P03LogY * q11EdgeS004G011082P03LogY) := pow_two q11EdgeS004G011082P03LogY
  have hBridge8 : (q11EdgeS004G011082P03LogY ^ 2) = N3.frac (106599849749414130711001) (3506357108447539973552601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G011082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G011082P03LogH5_exact : hsum (q11EdgeS004G011082P03LogY ^ 2) 5 1 = q11EdgeS004G011082P03LogH5 := by
  have hBridge1 : q11EdgeS004G011082P03LogY = N3.frac (-326496324251) (1872526931301) := rfl
  have hInt2 : (1872526931301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1872526931301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3506357108447539973552601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-326496324251 : Int) * (-326496324251 : Int) * (3506357108447539973552601 : Int) = (106599849749414130711001 : Int) * 1872526931301 * 1872526931301 := rfl
  have hBridge6 : (q11EdgeS004G011082P03LogY * q11EdgeS004G011082P03LogY) = N3.frac (106599849749414130711001) (3506357108447539973552601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P03LogY ^ 2) = (q11EdgeS004G011082P03LogY * q11EdgeS004G011082P03LogY) := pow_two q11EdgeS004G011082P03LogY
  have hBridge8 : (q11EdgeS004G011082P03LogY ^ 2) = N3.frac (106599849749414130711001) (3506357108447539973552601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G011082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3506357108447539973552601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (106599849749414130711001 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3506357108447539973552601 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G011082P03LogY ^ 2) * q11EdgeS004G011082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G011082P03LogY ^ 2) * q11EdgeS004G011082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G011082P03LogY ^ 2) * q11EdgeS004G011082P03LogH6)) = q11EdgeS004G011082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G011082P03LogY ^ 2) 5 0 q11EdgeS004G011082P03LogH6 q11EdgeS004G011082P03LogH5 q11EdgeS004G011082P03LogH6_exact hBridge32
theorem q11EdgeS004G011082P03LogH4_exact : hsum (q11EdgeS004G011082P03LogY ^ 2) 4 2 = q11EdgeS004G011082P03LogH4 := by
  have hBridge1 : q11EdgeS004G011082P03LogY = N3.frac (-326496324251) (1872526931301) := rfl
  have hInt2 : (1872526931301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1872526931301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3506357108447539973552601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-326496324251 : Int) * (-326496324251 : Int) * (3506357108447539973552601 : Int) = (106599849749414130711001 : Int) * 1872526931301 * 1872526931301 := rfl
  have hBridge6 : (q11EdgeS004G011082P03LogY * q11EdgeS004G011082P03LogY) = N3.frac (106599849749414130711001) (3506357108447539973552601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P03LogY ^ 2) = (q11EdgeS004G011082P03LogY * q11EdgeS004G011082P03LogY) := pow_two q11EdgeS004G011082P03LogY
  have hBridge8 : (q11EdgeS004G011082P03LogY ^ 2) = N3.frac (106599849749414130711001) (3506357108447539973552601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082P03LogH4 = N3.frac (488016380748983541796020) (4285547576991437745453179) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G011082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3506357108447539973552601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (38569928192922939709078611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (106599849749414130711001 : Int) * (1 : Int) * (38569928192922939709078611 : Int) = (106599849749414130711001 : Int) * 3506357108447539973552601 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G011082P03LogY ^ 2) * q11EdgeS004G011082P03LogH5) = N3.frac (106599849749414130711001) (38569928192922939709078611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (38569928192922939709078611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4285547576991437745453179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 38569928192922939709078611 + (106599849749414130711001 : Int) * 9) * (4285547576991437745453179 : Int) = (488016380748983541796020 : Int) * 9 * 38569928192922939709078611 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G011082P03LogY ^ 2) * q11EdgeS004G011082P03LogH5)) = N3.frac (488016380748983541796020) (4285547576991437745453179) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4285547576991437745453179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4285547576991437745453179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (488016380748983541796020 : Int) * 4285547576991437745453179 = (488016380748983541796020 : Int) * 4285547576991437745453179 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G011082P03LogY ^ 2) * q11EdgeS004G011082P03LogH5)) = q11EdgeS004G011082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G011082P03LogY ^ 2) 4 1 q11EdgeS004G011082P03LogH5 q11EdgeS004G011082P03LogH4 q11EdgeS004G011082P03LogH5_exact hBridge32
theorem q11EdgeS004G011082P03LogH3_exact : hsum (q11EdgeS004G011082P03LogY ^ 2) 3 3 = q11EdgeS004G011082P03LogH3 := by
  have hBridge1 : q11EdgeS004G011082P03LogY = N3.frac (-326496324251) (1872526931301) := rfl
  have hInt2 : (1872526931301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1872526931301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3506357108447539973552601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-326496324251 : Int) * (-326496324251 : Int) * (3506357108447539973552601 : Int) = (106599849749414130711001 : Int) * 1872526931301 * 1872526931301 := rfl
  have hBridge6 : (q11EdgeS004G011082P03LogY * q11EdgeS004G011082P03LogY) = N3.frac (106599849749414130711001) (3506357108447539973552601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P03LogY ^ 2) = (q11EdgeS004G011082P03LogY * q11EdgeS004G011082P03LogY) := pow_two q11EdgeS004G011082P03LogY
  have hBridge8 : (q11EdgeS004G011082P03LogY ^ 2) = N3.frac (106599849749414130711001) (3506357108447539973552601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082P03LogH3 = N3.frac (5130272506738573504216365116165190394247041093573) (35062207157072803967406957166631572881331791393351) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G011082P03LogH4 = N3.frac (488016380748983541796020) (4285547576991437745453179) := rfl
  have hInt19 : (3506357108447539973552601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4285547576991437745453179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5008886736724686281058136738090224697333113056193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (106599849749414130711001 : Int) * (488016380748983541796020 : Int) * (5008886736724686281058136738090224697333113056193 : Int) = (17340824287698174736889768296423670987704005340 : Int) * 3506357108447539973552601 * 4285547576991437745453179 := rfl
  have hBridge23 : ((q11EdgeS004G011082P03LogY ^ 2) * q11EdgeS004G011082P03LogH4) = N3.frac (17340824287698174736889768296423670987704005340) (5008886736724686281058136738090224697333113056193) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5008886736724686281058136738090224697333113056193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (35062207157072803967406957166631572881331791393351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5008886736724686281058136738090224697333113056193 + (17340824287698174736889768296423670987704005340 : Int) * 7) * (35062207157072803967406957166631572881331791393351 : Int) = (5130272506738573504216365116165190394247041093573 : Int) * 7 * 5008886736724686281058136738090224697333113056193 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G011082P03LogY ^ 2) * q11EdgeS004G011082P03LogH4)) = N3.frac (5130272506738573504216365116165190394247041093573) (35062207157072803967406957166631572881331791393351) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (35062207157072803967406957166631572881331791393351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (35062207157072803967406957166631572881331791393351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5130272506738573504216365116165190394247041093573 : Int) * 35062207157072803967406957166631572881331791393351 = (5130272506738573504216365116165190394247041093573 : Int) * 35062207157072803967406957166631572881331791393351 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G011082P03LogY ^ 2) * q11EdgeS004G011082P03LogH4)) = q11EdgeS004G011082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G011082P03LogY ^ 2) 3 2 q11EdgeS004G011082P03LogH4 q11EdgeS004G011082P03LogH3 q11EdgeS004G011082P03LogH4_exact hBridge32
theorem q11EdgeS004G011082P03LogH2_exact : hsum (q11EdgeS004G011082P03LogY ^ 2) 2 4 = q11EdgeS004G011082P03LogH2 := by
  have hBridge1 : q11EdgeS004G011082P03LogY = N3.frac (-326496324251) (1872526931301) := rfl
  have hInt2 : (1872526931301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1872526931301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3506357108447539973552601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-326496324251 : Int) * (-326496324251 : Int) * (3506357108447539973552601 : Int) = (106599849749414130711001 : Int) * 1872526931301 * 1872526931301 := rfl
  have hBridge6 : (q11EdgeS004G011082P03LogY * q11EdgeS004G011082P03LogY) = N3.frac (106599849749414130711001) (3506357108447539973552601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P03LogY ^ 2) = (q11EdgeS004G011082P03LogY * q11EdgeS004G011082P03LogY) := pow_two q11EdgeS004G011082P03LogY
  have hBridge8 : (q11EdgeS004G011082P03LogY ^ 2) = N3.frac (106599849749414130711001) (3506357108447539973552601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082P03LogH2 = N3.frac (125675050695021848573244672110578686277475319618042271279883262430587638816) (614703096515312189641900823868416735126186349119730193594633840876400779755) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G011082P03LogH3 = N3.frac (5130272506738573504216365116165190394247041093573) (35062207157072803967406957166631572881331791393351) := rfl
  have hInt19 : (3506357108447539973552601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (35062207157072803967406957166631572881331791393351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (122940619303062437928380164773683347025237269823946038718926768175280155951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (106599849749414130711001 : Int) * (5130272506738573504216365116165190394247041093573 : Int) * (122940619303062437928380164773683347025237269823946038718926768175280155951 : Int) = (546886278391882128972901467379067850447609958819246512191298851061496573 : Int) * 3506357108447539973552601 * 35062207157072803967406957166631572881331791393351 := rfl
  have hBridge23 : ((q11EdgeS004G011082P03LogY ^ 2) * q11EdgeS004G011082P03LogH3) = N3.frac (546886278391882128972901467379067850447609958819246512191298851061496573) (122940619303062437928380164773683347025237269823946038718926768175280155951) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (122940619303062437928380164773683347025237269823946038718926768175280155951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (614703096515312189641900823868416735126186349119730193594633840876400779755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 122940619303062437928380164773683347025237269823946038718926768175280155951 + (546886278391882128972901467379067850447609958819246512191298851061496573 : Int) * 5) * (614703096515312189641900823868416735126186349119730193594633840876400779755 : Int) = (125675050695021848573244672110578686277475319618042271279883262430587638816 : Int) * 5 * 122940619303062437928380164773683347025237269823946038718926768175280155951 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G011082P03LogY ^ 2) * q11EdgeS004G011082P03LogH3)) = N3.frac (125675050695021848573244672110578686277475319618042271279883262430587638816) (614703096515312189641900823868416735126186349119730193594633840876400779755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (614703096515312189641900823868416735126186349119730193594633840876400779755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (614703096515312189641900823868416735126186349119730193594633840876400779755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (125675050695021848573244672110578686277475319618042271279883262430587638816 : Int) * 614703096515312189641900823868416735126186349119730193594633840876400779755 = (125675050695021848573244672110578686277475319618042271279883262430587638816 : Int) * 614703096515312189641900823868416735126186349119730193594633840876400779755 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G011082P03LogY ^ 2) * q11EdgeS004G011082P03LogH3)) = q11EdgeS004G011082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G011082P03LogY ^ 2) 2 3 q11EdgeS004G011082P03LogH3 q11EdgeS004G011082P03LogH2 q11EdgeS004G011082P03LogH3_exact hBridge32
theorem q11EdgeS004G011082P03LogH1_exact : hsum (q11EdgeS004G011082P03LogY ^ 2) 1 5 = q11EdgeS004G011082P03LogH1 := by
  have hBridge1 : q11EdgeS004G011082P03LogY = N3.frac (-326496324251) (1872526931301) := rfl
  have hInt2 : (1872526931301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1872526931301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3506357108447539973552601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-326496324251 : Int) * (-326496324251 : Int) * (3506357108447539973552601 : Int) = (106599849749414130711001 : Int) * 1872526931301 * 1872526931301 := rfl
  have hBridge6 : (q11EdgeS004G011082P03LogY * q11EdgeS004G011082P03LogY) = N3.frac (106599849749414130711001) (3506357108447539973552601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P03LogY ^ 2) = (q11EdgeS004G011082P03LogY * q11EdgeS004G011082P03LogY) := pow_two q11EdgeS004G011082P03LogY
  have hBridge8 : (q11EdgeS004G011082P03LogY ^ 2) = N3.frac (106599849749414130711001) (3506357108447539973552601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082P03LogH1 = N3.frac (731853132205065711160642090078578086379743966437703390190130491915196073267962840637747643168612401) (2155368572051179134547087685678444281606909800530168053878238765932848050351985704950871593908392755) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G011082P03LogH2 = N3.frac (125675050695021848573244672110578686277475319618042271279883262430587638816) (614703096515312189641900823868416735126186349119730193594633840876400779755) := rfl
  have hInt19 : (3506357108447539973552601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (614703096515312189641900823868416735126186349119730193594633840876400779755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2155368572051179134547087685678444281606909800530168053878238765932848050351985704950871593908392755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (106599849749414130711001 : Int) * (125675050695021848573244672110578686277475319618042271279883262430587638816 : Int) * (2155368572051179134547087685678444281606909800530168053878238765932848050351985704950871593908392755 : Int) = (13396941521339332978279528185763325844107366260980705564050903270913389817300938987457111865814816 : Int) * 3506357108447539973552601 * 614703096515312189641900823868416735126186349119730193594633840876400779755 := rfl
  have hBridge23 : ((q11EdgeS004G011082P03LogY ^ 2) * q11EdgeS004G011082P03LogH2) = N3.frac (13396941521339332978279528185763325844107366260980705564050903270913389817300938987457111865814816) (2155368572051179134547087685678444281606909800530168053878238765932848050351985704950871593908392755) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2155368572051179134547087685678444281606909800530168053878238765932848050351985704950871593908392755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2155368572051179134547087685678444281606909800530168053878238765932848050351985704950871593908392755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2155368572051179134547087685678444281606909800530168053878238765932848050351985704950871593908392755 + (13396941521339332978279528185763325844107366260980705564050903270913389817300938987457111865814816 : Int) * 3) * (2155368572051179134547087685678444281606909800530168053878238765932848050351985704950871593908392755 : Int) = (731853132205065711160642090078578086379743966437703390190130491915196073267962840637747643168612401 : Int) * 3 * 2155368572051179134547087685678444281606909800530168053878238765932848050351985704950871593908392755 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G011082P03LogY ^ 2) * q11EdgeS004G011082P03LogH2)) = N3.frac (731853132205065711160642090078578086379743966437703390190130491915196073267962840637747643168612401) (2155368572051179134547087685678444281606909800530168053878238765932848050351985704950871593908392755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2155368572051179134547087685678444281606909800530168053878238765932848050351985704950871593908392755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2155368572051179134547087685678444281606909800530168053878238765932848050351985704950871593908392755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (731853132205065711160642090078578086379743966437703390190130491915196073267962840637747643168612401 : Int) * 2155368572051179134547087685678444281606909800530168053878238765932848050351985704950871593908392755 = (731853132205065711160642090078578086379743966437703390190130491915196073267962840637747643168612401 : Int) * 2155368572051179134547087685678444281606909800530168053878238765932848050351985704950871593908392755 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G011082P03LogY ^ 2) * q11EdgeS004G011082P03LogH2)) = q11EdgeS004G011082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G011082P03LogY ^ 2) 1 4 q11EdgeS004G011082P03LogH2 q11EdgeS004G011082P03LogH1 q11EdgeS004G011082P03LogH2_exact hBridge32
theorem q11EdgeS004G011082P03LogH0_exact : hsum (q11EdgeS004G011082P03LogY ^ 2) 0 6 = q11EdgeS004G011082P03LogH0 := by
  have hBridge1 : q11EdgeS004G011082P03LogY = N3.frac (-326496324251) (1872526931301) := rfl
  have hInt2 : (1872526931301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1872526931301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3506357108447539973552601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-326496324251 : Int) * (-326496324251 : Int) * (3506357108447539973552601 : Int) = (106599849749414130711001 : Int) * 1872526931301 * 1872526931301 := rfl
  have hBridge6 : (q11EdgeS004G011082P03LogY * q11EdgeS004G011082P03LogY) = N3.frac (106599849749414130711001) (3506357108447539973552601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P03LogY ^ 2) = (q11EdgeS004G011082P03LogY * q11EdgeS004G011082P03LogY) := pow_two q11EdgeS004G011082P03LogY
  have hBridge8 : (q11EdgeS004G011082P03LogY ^ 2) = N3.frac (106599849749414130711001) (3506357108447539973552601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082P03LogH0 = N3.frac (7635507347867773812656746032073942170222697062079991742879257239617707278899365179289085407298980235662900958554620075529156) (7557491913936075691932361360155303540201360483669771721353456222650690931369935735029767492458639129355738191711467359805755) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G011082P03LogH1 = N3.frac (731853132205065711160642090078578086379743966437703390190130491915196073267962840637747643168612401) (2155368572051179134547087685678444281606909800530168053878238765932848050351985704950871593908392755) := rfl
  have hInt19 : (3506357108447539973552601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2155368572051179134547087685678444281606909800530168053878238765932848050351985704950871593908392755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7557491913936075691932361360155303540201360483669771721353456222650690931369935735029767492458639129355738191711467359805755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (106599849749414130711001 : Int) * (731853132205065711160642090078578086379743966437703390190130491915196073267962840637747643168612401 : Int) * (7557491913936075691932361360155303540201360483669771721353456222650690931369935735029767492458639129355738191711467359805755 : Int) = (78015433931698120724384671918638630021336578410220021525801016967016347529429444259317914840341106307162766843152715723401 : Int) * 3506357108447539973552601 * 2155368572051179134547087685678444281606909800530168053878238765932848050351985704950871593908392755 := rfl
  have hBridge23 : ((q11EdgeS004G011082P03LogY ^ 2) * q11EdgeS004G011082P03LogH1) = N3.frac (78015433931698120724384671918638630021336578410220021525801016967016347529429444259317914840341106307162766843152715723401) (7557491913936075691932361360155303540201360483669771721353456222650690931369935735029767492458639129355738191711467359805755) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7557491913936075691932361360155303540201360483669771721353456222650690931369935735029767492458639129355738191711467359805755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7557491913936075691932361360155303540201360483669771721353456222650690931369935735029767492458639129355738191711467359805755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7557491913936075691932361360155303540201360483669771721353456222650690931369935735029767492458639129355738191711467359805755 + (78015433931698120724384671918638630021336578410220021525801016967016347529429444259317914840341106307162766843152715723401 : Int) * 1) * (7557491913936075691932361360155303540201360483669771721353456222650690931369935735029767492458639129355738191711467359805755 : Int) = (7635507347867773812656746032073942170222697062079991742879257239617707278899365179289085407298980235662900958554620075529156 : Int) * 1 * 7557491913936075691932361360155303540201360483669771721353456222650690931369935735029767492458639129355738191711467359805755 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G011082P03LogY ^ 2) * q11EdgeS004G011082P03LogH1)) = N3.frac (7635507347867773812656746032073942170222697062079991742879257239617707278899365179289085407298980235662900958554620075529156) (7557491913936075691932361360155303540201360483669771721353456222650690931369935735029767492458639129355738191711467359805755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7557491913936075691932361360155303540201360483669771721353456222650690931369935735029767492458639129355738191711467359805755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7557491913936075691932361360155303540201360483669771721353456222650690931369935735029767492458639129355738191711467359805755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7635507347867773812656746032073942170222697062079991742879257239617707278899365179289085407298980235662900958554620075529156 : Int) * 7557491913936075691932361360155303540201360483669771721353456222650690931369935735029767492458639129355738191711467359805755 = (7635507347867773812656746032073942170222697062079991742879257239617707278899365179289085407298980235662900958554620075529156 : Int) * 7557491913936075691932361360155303540201360483669771721353456222650690931369935735029767492458639129355738191711467359805755 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G011082P03LogY ^ 2) * q11EdgeS004G011082P03LogH1)) = q11EdgeS004G011082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G011082P03LogY ^ 2) 0 5 q11EdgeS004G011082P03LogH1 q11EdgeS004G011082P03LogH0 q11EdgeS004G011082P03LogH1_exact hBridge32
theorem q11EdgeS004G011082P03LogP0_exact : (q11EdgeS004G011082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G011082P03LogP0 := by
  have hBridge1 : q11EdgeS004G011082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G011082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G011082P03LogP1_exact : (q11EdgeS004G011082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G011082P03LogP1 := by
  have hBridge1 : q11EdgeS004G011082P03LogP1 = N3.frac (106599849749414130711001) (3506357108447539973552601) := rfl
  have hBridge2 : q11EdgeS004G011082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G011082P03LogY = N3.frac (-326496324251) (1872526931301) := rfl
  have hInt4 : (1872526931301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1872526931301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3506357108447539973552601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-326496324251 : Int) * (-326496324251 : Int) * (3506357108447539973552601 : Int) = (106599849749414130711001 : Int) * 1872526931301 * 1872526931301 := rfl
  have hBridge8 : (q11EdgeS004G011082P03LogY * q11EdgeS004G011082P03LogY) = N3.frac (106599849749414130711001) (3506357108447539973552601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082P03LogY ^ 2) = (q11EdgeS004G011082P03LogY * q11EdgeS004G011082P03LogY) := pow_two q11EdgeS004G011082P03LogY
  have hBridge10 : (q11EdgeS004G011082P03LogY ^ 2) = N3.frac (106599849749414130711001) (3506357108447539973552601) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3506357108447539973552601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3506357108447539973552601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (106599849749414130711001 : Int) * (3506357108447539973552601 : Int) = (106599849749414130711001 : Int) * 1 * 3506357108447539973552601 := rfl
  have hBridge15 : (q11EdgeS004G011082P03LogP0 * (q11EdgeS004G011082P03LogY ^ 2)) = N3.frac (106599849749414130711001) (3506357108447539973552601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3506357108447539973552601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3506357108447539973552601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (106599849749414130711001 : Int) * 3506357108447539973552601 = (106599849749414130711001 : Int) * 3506357108447539973552601 := rfl
  have hBridge19 : (q11EdgeS004G011082P03LogP0 * (q11EdgeS004G011082P03LogY ^ 2)) = q11EdgeS004G011082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082P03LogY ^ 2) 0 q11EdgeS004G011082P03LogP0 q11EdgeS004G011082P03LogP1 q11EdgeS004G011082P03LogP0_exact hBridge19
theorem q11EdgeS004G011082P03LogP2_exact : (q11EdgeS004G011082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G011082P03LogP2 := by
  have hBridge1 : q11EdgeS004G011082P03LogP2 = N3.frac (11363527966597667906139477787023292193782422001) (12294540171960593598960881084403278802544913865201) := rfl
  have hBridge2 : q11EdgeS004G011082P03LogP1 = N3.frac (106599849749414130711001) (3506357108447539973552601) := rfl
  have hBridge3 : q11EdgeS004G011082P03LogY = N3.frac (-326496324251) (1872526931301) := rfl
  have hInt4 : (1872526931301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1872526931301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3506357108447539973552601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-326496324251 : Int) * (-326496324251 : Int) * (3506357108447539973552601 : Int) = (106599849749414130711001 : Int) * 1872526931301 * 1872526931301 := rfl
  have hBridge8 : (q11EdgeS004G011082P03LogY * q11EdgeS004G011082P03LogY) = N3.frac (106599849749414130711001) (3506357108447539973552601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082P03LogY ^ 2) = (q11EdgeS004G011082P03LogY * q11EdgeS004G011082P03LogY) := pow_two q11EdgeS004G011082P03LogY
  have hBridge10 : (q11EdgeS004G011082P03LogY ^ 2) = N3.frac (106599849749414130711001) (3506357108447539973552601) := hBridge9.trans hBridge8
  have hInt11 : (3506357108447539973552601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3506357108447539973552601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12294540171960593598960881084403278802544913865201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (106599849749414130711001 : Int) * (106599849749414130711001 : Int) * (12294540171960593598960881084403278802544913865201 : Int) = (11363527966597667906139477787023292193782422001 : Int) * 3506357108447539973552601 * 3506357108447539973552601 := rfl
  have hBridge15 : (q11EdgeS004G011082P03LogP1 * (q11EdgeS004G011082P03LogY ^ 2)) = N3.frac (11363527966597667906139477787023292193782422001) (12294540171960593598960881084403278802544913865201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12294540171960593598960881084403278802544913865201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12294540171960593598960881084403278802544913865201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11363527966597667906139477787023292193782422001 : Int) * 12294540171960593598960881084403278802544913865201 = (11363527966597667906139477787023292193782422001 : Int) * 12294540171960593598960881084403278802544913865201 := rfl
  have hBridge19 : (q11EdgeS004G011082P03LogP1 * (q11EdgeS004G011082P03LogY ^ 2)) = q11EdgeS004G011082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082P03LogY ^ 2) 1 q11EdgeS004G011082P03LogP1 q11EdgeS004G011082P03LogP2 q11EdgeS004G011082P03LogP1_exact hBridge19
theorem q11EdgeS004G011082P03LogP3_exact : (q11EdgeS004G011082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G011082P03LogP3 := by
  have hBridge1 : q11EdgeS004G011082P03LogP3 = N3.frac (1211350373862576875444554606722883990689545579351470815243769955133001) (43109048327047867845016421414148706099758523185020039550792503126396937801) := rfl
  have hBridge2 : q11EdgeS004G011082P03LogP2 = N3.frac (11363527966597667906139477787023292193782422001) (12294540171960593598960881084403278802544913865201) := rfl
  have hBridge3 : q11EdgeS004G011082P03LogY = N3.frac (-326496324251) (1872526931301) := rfl
  have hInt4 : (1872526931301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1872526931301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3506357108447539973552601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-326496324251 : Int) * (-326496324251 : Int) * (3506357108447539973552601 : Int) = (106599849749414130711001 : Int) * 1872526931301 * 1872526931301 := rfl
  have hBridge8 : (q11EdgeS004G011082P03LogY * q11EdgeS004G011082P03LogY) = N3.frac (106599849749414130711001) (3506357108447539973552601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082P03LogY ^ 2) = (q11EdgeS004G011082P03LogY * q11EdgeS004G011082P03LogY) := pow_two q11EdgeS004G011082P03LogY
  have hBridge10 : (q11EdgeS004G011082P03LogY ^ 2) = N3.frac (106599849749414130711001) (3506357108447539973552601) := hBridge9.trans hBridge8
  have hInt11 : (12294540171960593598960881084403278802544913865201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3506357108447539973552601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (43109048327047867845016421414148706099758523185020039550792503126396937801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11363527966597667906139477787023292193782422001 : Int) * (106599849749414130711001 : Int) * (43109048327047867845016421414148706099758523185020039550792503126396937801 : Int) = (1211350373862576875444554606722883990689545579351470815243769955133001 : Int) * 12294540171960593598960881084403278802544913865201 * 3506357108447539973552601 := rfl
  have hBridge15 : (q11EdgeS004G011082P03LogP2 * (q11EdgeS004G011082P03LogY ^ 2)) = N3.frac (1211350373862576875444554606722883990689545579351470815243769955133001) (43109048327047867845016421414148706099758523185020039550792503126396937801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (43109048327047867845016421414148706099758523185020039550792503126396937801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (43109048327047867845016421414148706099758523185020039550792503126396937801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1211350373862576875444554606722883990689545579351470815243769955133001 : Int) * 43109048327047867845016421414148706099758523185020039550792503126396937801 = (1211350373862576875444554606722883990689545579351470815243769955133001 : Int) * 43109048327047867845016421414148706099758523185020039550792503126396937801 := rfl
  have hBridge19 : (q11EdgeS004G011082P03LogP2 * (q11EdgeS004G011082P03LogY ^ 2)) = q11EdgeS004G011082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082P03LogY ^ 2) 2 q11EdgeS004G011082P03LogP2 q11EdgeS004G011082P03LogP3 q11EdgeS004G011082P03LogP2_exact hBridge19
theorem q11EdgeS004G011082P03LogP4_exact : (q11EdgeS004G011082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G011082P03LogP4 := by
  have hBridge1 : q11EdgeS004G011082P03LogP4 = N3.frac (129129767847647329087950444784979093104698991545595447542178837098690381472121660573648844001) (151155718039952822422782772761864923645159908089128668713538822545939993141567828658892293598770401) := rfl
  have hBridge2 : q11EdgeS004G011082P03LogP3 = N3.frac (1211350373862576875444554606722883990689545579351470815243769955133001) (43109048327047867845016421414148706099758523185020039550792503126396937801) := rfl
  have hBridge3 : q11EdgeS004G011082P03LogY = N3.frac (-326496324251) (1872526931301) := rfl
  have hInt4 : (1872526931301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1872526931301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3506357108447539973552601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-326496324251 : Int) * (-326496324251 : Int) * (3506357108447539973552601 : Int) = (106599849749414130711001 : Int) * 1872526931301 * 1872526931301 := rfl
  have hBridge8 : (q11EdgeS004G011082P03LogY * q11EdgeS004G011082P03LogY) = N3.frac (106599849749414130711001) (3506357108447539973552601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082P03LogY ^ 2) = (q11EdgeS004G011082P03LogY * q11EdgeS004G011082P03LogY) := pow_two q11EdgeS004G011082P03LogY
  have hBridge10 : (q11EdgeS004G011082P03LogY ^ 2) = N3.frac (106599849749414130711001) (3506357108447539973552601) := hBridge9.trans hBridge8
  have hInt11 : (43109048327047867845016421414148706099758523185020039550792503126396937801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3506357108447539973552601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (151155718039952822422782772761864923645159908089128668713538822545939993141567828658892293598770401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1211350373862576875444554606722883990689545579351470815243769955133001 : Int) * (106599849749414130711001 : Int) * (151155718039952822422782772761864923645159908089128668713538822545939993141567828658892293598770401 : Int) = (129129767847647329087950444784979093104698991545595447542178837098690381472121660573648844001 : Int) * 43109048327047867845016421414148706099758523185020039550792503126396937801 * 3506357108447539973552601 := rfl
  have hBridge15 : (q11EdgeS004G011082P03LogP3 * (q11EdgeS004G011082P03LogY ^ 2)) = N3.frac (129129767847647329087950444784979093104698991545595447542178837098690381472121660573648844001) (151155718039952822422782772761864923645159908089128668713538822545939993141567828658892293598770401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (151155718039952822422782772761864923645159908089128668713538822545939993141567828658892293598770401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (151155718039952822422782772761864923645159908089128668713538822545939993141567828658892293598770401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (129129767847647329087950444784979093104698991545595447542178837098690381472121660573648844001 : Int) * 151155718039952822422782772761864923645159908089128668713538822545939993141567828658892293598770401 = (129129767847647329087950444784979093104698991545595447542178837098690381472121660573648844001 : Int) * 151155718039952822422782772761864923645159908089128668713538822545939993141567828658892293598770401 := rfl
  have hBridge19 : (q11EdgeS004G011082P03LogP3 * (q11EdgeS004G011082P03LogY ^ 2)) = q11EdgeS004G011082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082P03LogY ^ 2) 3 q11EdgeS004G011082P03LogP3 q11EdgeS004G011082P03LogP4 q11EdgeS004G011082P03LogP3_exact hBridge19
theorem q11EdgeS004G011082P03LogP5_exact : (q11EdgeS004G011082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G011082P03LogP5 := by
  have hBridge1 : q11EdgeS004G011082P03LogP5 = N3.frac (13765213850735933006486814878276783483627852009024665160637540505408493069344038453084353579547477991040035863555001) (530005926431880632940711056426475832689446059893724250588424202627451052329839648950139538432164302578194626431713295363001) := rfl
  have hBridge2 : q11EdgeS004G011082P03LogP4 = N3.frac (129129767847647329087950444784979093104698991545595447542178837098690381472121660573648844001) (151155718039952822422782772761864923645159908089128668713538822545939993141567828658892293598770401) := rfl
  have hBridge3 : q11EdgeS004G011082P03LogY = N3.frac (-326496324251) (1872526931301) := rfl
  have hInt4 : (1872526931301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1872526931301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3506357108447539973552601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-326496324251 : Int) * (-326496324251 : Int) * (3506357108447539973552601 : Int) = (106599849749414130711001 : Int) * 1872526931301 * 1872526931301 := rfl
  have hBridge8 : (q11EdgeS004G011082P03LogY * q11EdgeS004G011082P03LogY) = N3.frac (106599849749414130711001) (3506357108447539973552601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082P03LogY ^ 2) = (q11EdgeS004G011082P03LogY * q11EdgeS004G011082P03LogY) := pow_two q11EdgeS004G011082P03LogY
  have hBridge10 : (q11EdgeS004G011082P03LogY ^ 2) = N3.frac (106599849749414130711001) (3506357108447539973552601) := hBridge9.trans hBridge8
  have hInt11 : (151155718039952822422782772761864923645159908089128668713538822545939993141567828658892293598770401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3506357108447539973552601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (530005926431880632940711056426475832689446059893724250588424202627451052329839648950139538432164302578194626431713295363001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (129129767847647329087950444784979093104698991545595447542178837098690381472121660573648844001 : Int) * (106599849749414130711001 : Int) * (530005926431880632940711056426475832689446059893724250588424202627451052329839648950139538432164302578194626431713295363001 : Int) = (13765213850735933006486814878276783483627852009024665160637540505408493069344038453084353579547477991040035863555001 : Int) * 151155718039952822422782772761864923645159908089128668713538822545939993141567828658892293598770401 * 3506357108447539973552601 := rfl
  have hBridge15 : (q11EdgeS004G011082P03LogP4 * (q11EdgeS004G011082P03LogY ^ 2)) = N3.frac (13765213850735933006486814878276783483627852009024665160637540505408493069344038453084353579547477991040035863555001) (530005926431880632940711056426475832689446059893724250588424202627451052329839648950139538432164302578194626431713295363001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (530005926431880632940711056426475832689446059893724250588424202627451052329839648950139538432164302578194626431713295363001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (530005926431880632940711056426475832689446059893724250588424202627451052329839648950139538432164302578194626431713295363001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13765213850735933006486814878276783483627852009024665160637540505408493069344038453084353579547477991040035863555001 : Int) * 530005926431880632940711056426475832689446059893724250588424202627451052329839648950139538432164302578194626431713295363001 = (13765213850735933006486814878276783483627852009024665160637540505408493069344038453084353579547477991040035863555001 : Int) * 530005926431880632940711056426475832689446059893724250588424202627451052329839648950139538432164302578194626431713295363001 := rfl
  have hBridge19 : (q11EdgeS004G011082P03LogP4 * (q11EdgeS004G011082P03LogY ^ 2)) = q11EdgeS004G011082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082P03LogY ^ 2) 4 q11EdgeS004G011082P03LogP4 q11EdgeS004G011082P03LogP5 q11EdgeS004G011082P03LogP4_exact hBridge19
theorem q11EdgeS004G011082P03LogP6_exact : (q11EdgeS004G011082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G011082P03LogP6 := by
  have hBridge1 : q11EdgeS004G011082P03LogP6 = N3.frac (1467369728257004769365910393396958331580406455207383234154380557776967661588539093208421904643807980786078667770800380757175320587599266001) (1858390047663748573417246805032855021778434289830267929292508701523115789614662989411196610727455125394574787580804069085168979872397691469862715601) := rfl
  have hBridge2 : q11EdgeS004G011082P03LogP5 = N3.frac (13765213850735933006486814878276783483627852009024665160637540505408493069344038453084353579547477991040035863555001) (530005926431880632940711056426475832689446059893724250588424202627451052329839648950139538432164302578194626431713295363001) := rfl
  have hBridge3 : q11EdgeS004G011082P03LogY = N3.frac (-326496324251) (1872526931301) := rfl
  have hInt4 : (1872526931301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1872526931301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3506357108447539973552601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-326496324251 : Int) * (-326496324251 : Int) * (3506357108447539973552601 : Int) = (106599849749414130711001 : Int) * 1872526931301 * 1872526931301 := rfl
  have hBridge8 : (q11EdgeS004G011082P03LogY * q11EdgeS004G011082P03LogY) = N3.frac (106599849749414130711001) (3506357108447539973552601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082P03LogY ^ 2) = (q11EdgeS004G011082P03LogY * q11EdgeS004G011082P03LogY) := pow_two q11EdgeS004G011082P03LogY
  have hBridge10 : (q11EdgeS004G011082P03LogY ^ 2) = N3.frac (106599849749414130711001) (3506357108447539973552601) := hBridge9.trans hBridge8
  have hInt11 : (530005926431880632940711056426475832689446059893724250588424202627451052329839648950139538432164302578194626431713295363001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3506357108447539973552601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1858390047663748573417246805032855021778434289830267929292508701523115789614662989411196610727455125394574787580804069085168979872397691469862715601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13765213850735933006486814878276783483627852009024665160637540505408493069344038453084353579547477991040035863555001 : Int) * (106599849749414130711001 : Int) * (1858390047663748573417246805032855021778434289830267929292508701523115789614662989411196610727455125394574787580804069085168979872397691469862715601 : Int) = (1467369728257004769365910393396958331580406455207383234154380557776967661588539093208421904643807980786078667770800380757175320587599266001 : Int) * 530005926431880632940711056426475832689446059893724250588424202627451052329839648950139538432164302578194626431713295363001 * 3506357108447539973552601 := rfl
  have hBridge15 : (q11EdgeS004G011082P03LogP5 * (q11EdgeS004G011082P03LogY ^ 2)) = N3.frac (1467369728257004769365910393396958331580406455207383234154380557776967661588539093208421904643807980786078667770800380757175320587599266001) (1858390047663748573417246805032855021778434289830267929292508701523115789614662989411196610727455125394574787580804069085168979872397691469862715601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1858390047663748573417246805032855021778434289830267929292508701523115789614662989411196610727455125394574787580804069085168979872397691469862715601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1858390047663748573417246805032855021778434289830267929292508701523115789614662989411196610727455125394574787580804069085168979872397691469862715601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1467369728257004769365910393396958331580406455207383234154380557776967661588539093208421904643807980786078667770800380757175320587599266001 : Int) * 1858390047663748573417246805032855021778434289830267929292508701523115789614662989411196610727455125394574787580804069085168979872397691469862715601 = (1467369728257004769365910393396958331580406455207383234154380557776967661588539093208421904643807980786078667770800380757175320587599266001 : Int) * 1858390047663748573417246805032855021778434289830267929292508701523115789614662989411196610727455125394574787580804069085168979872397691469862715601 := rfl
  have hBridge19 : (q11EdgeS004G011082P03LogP5 * (q11EdgeS004G011082P03LogY ^ 2)) = q11EdgeS004G011082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082P03LogY ^ 2) 5 q11EdgeS004G011082P03LogP5 q11EdgeS004G011082P03LogP6 q11EdgeS004G011082P03LogP5_exact hBridge19
def q11EdgeS004G011082P03LogPositive : QI := ⟨((1136864040391 : Rat) / 1099511627776), ((568432020509 : Rat) / 549755813888)⟩
theorem q11EdgeS004G011082P03LogPositive_exact : logPos q11EdgeS004G011082P03LogArgument q11EdgeS004G011082P03LogK = q11EdgeS004G011082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G011082P03LogArgument q11EdgeS004G011082P03LogK q11EdgeS004G011082P03LogDown q11EdgeS004G011082P03LogUp q11EdgeS004G011082P03LogY q11EdgeS004G011082P03LogH0 q11EdgeS004G011082P03LogP6 q11EdgeS004G011082P03LogPositive
    q11EdgeS004G011082P03LogDown_exact q11EdgeS004G011082P03LogUp_exact q11EdgeS004G011082P03LogY_exact q11EdgeS004G011082P03LogH0_exact q11EdgeS004G011082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G011082P03LogDown = N3.frac (773015303525) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G011082P03LogUp = N3.frac (386507651763) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G011082P03LogY = N3.frac (-326496324251) (1872526931301) := rfl
  have hBridge7 : q11EdgeS004G011082P03LogH0 = N3.frac (7635507347867773812656746032073942170222697062079991742879257239617707278899365179289085407298980235662900958554620075529156) (7557491913936075691932361360155303540201360483669771721353456222650690931369935735029767492458639129355738191711467359805755) := rfl
  have hBridge8 : q11EdgeS004G011082P03LogP6 = N3.frac (1467369728257004769365910393396958331580406455207383234154380557776967661588539093208421904643807980786078667770800380757175320587599266001) (1858390047663748573417246805032855021778434289830267929292508701523115789614662989411196610727455125394574787580804069085168979872397691469862715601) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (773015303525 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 773015303524 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G011082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1872526931301 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1872526931300 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-326496324251 : Int) * 1 < (0 : Int) * 1872526931301 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 326496324250 rfl
  have hBridge16 : q11EdgeS004G011082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G011082P03LogY) = N3.frac (326496324251) (1872526931301) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-326496324251) (1872526931301))
  have hInt18 : (1872526931301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (7557491913936075691932361360155303540201360483669771721353456222650690931369935735029767492458639129355738191711467359805755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14151607141934841011692564860586236990913435034111442764441175834970341297765535357924870372541101188559062821301040808468894841589437255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-326496324251 : Int) * (7635507347867773812656746032073942170222697062079991742879257239617707278899365179289085407298980235662900958554620075529156 : Int) * (14151607141934841011692564860586236990913435034111442764441175834970341297765535357924870372541101188559062821301040808468894841589437255 : Int) = (-2492965082870329732210703480250571468816852336860614060582508592048262159012730023975227978806720253124634905295547948474081427780362156 : Int) * 1872526931301 * 7557491913936075691932361360155303540201360483669771721353456222650690931369935735029767492458639129355738191711467359805755 := rfl
  have hBridge22 : (q11EdgeS004G011082P03LogY * q11EdgeS004G011082P03LogH0) = N3.frac (-2492965082870329732210703480250571468816852336860614060582508592048262159012730023975227978806720253124634905295547948474081427780362156) (14151607141934841011692564860586236990913435034111442764441175834970341297765535357924870372541101188559062821301040808468894841589437255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (14151607141934841011692564860586236990913435034111442764441175834970341297765535357924870372541101188559062821301040808468894841589437255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14151607141934841011692564860586236990913435034111442764441175834970341297765535357924870372541101188559062821301040808468894841589437255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-2492965082870329732210703480250571468816852336860614060582508592048262159012730023975227978806720253124634905295547948474081427780362156 : Int) * (14151607141934841011692564860586236990913435034111442764441175834970341297765535357924870372541101188559062821301040808468894841589437255 : Int) = (-4985930165740659464421406960501142937633704673721228121165017184096524318025460047950455957613440506249269810591095896948162855560724312 : Int) * 1 * 14151607141934841011692564860586236990913435034111442764441175834970341297765535357924870372541101188559062821301040808468894841589437255 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G011082P03LogY * q11EdgeS004G011082P03LogH0)) = N3.frac (-4985930165740659464421406960501142937633704673721228121165017184096524318025460047950455957613440506249269810591095896948162855560724312) (14151607141934841011692564860586236990913435034111442764441175834970341297765535357924870372541101188559062821301040808468894841589437255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1872526931301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1858390047663748573417246805032855021778434289830267929292508701523115789614662989411196610727455125394574787580804069085168979872397691469862715601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3479885413112118240483413662896318656413599084276344837784736966870920154243244412835447046335853403224287283782426969058185472291497483761138614968095027926901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (326496324251 : Int) * (1467369728257004769365910393396958331580406455207383234154380557776967661588539093208421904643807980786078667770800380757175320587599266001 : Int) * (3479885413112118240483413662896318656413599084276344837784736966870920154243244412835447046335853403224287283782426969058185472291497483761138614968095027926901 : Int) = (479090822593100786240945751468344276784812359277763303867689692383999073377552897521566430102595733154113118579289344465488974365423685801912096090251 : Int) * 1872526931301 * 1858390047663748573417246805032855021778434289830267929292508701523115789614662989411196610727455125394574787580804069085168979872397691469862715601 := rfl
  have hBridge32 : ((-q11EdgeS004G011082P03LogY) * q11EdgeS004G011082P03LogP6) = N3.frac (479090822593100786240945751468344276784812359277763303867689692383999073377552897521566430102595733154113118579289344465488974365423685801912096090251) (3479885413112118240483413662896318656413599084276344837784736966870920154243244412835447046335853403224287283782426969058185472291497483761138614968095027926901) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1872526931301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1872526931301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3506357108447539973552601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-326496324251 : Int) * (-326496324251 : Int) * (3506357108447539973552601 : Int) = (106599849749414130711001 : Int) * 1872526931301 * 1872526931301 := rfl
  have hBridge37 : (q11EdgeS004G011082P03LogY * q11EdgeS004G011082P03LogY) = N3.frac (106599849749414130711001) (3506357108447539973552601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G011082P03LogY ^ 2) = (q11EdgeS004G011082P03LogY * q11EdgeS004G011082P03LogY) := pow_two q11EdgeS004G011082P03LogY
  have hBridge39 : (q11EdgeS004G011082P03LogY ^ 2) = N3.frac (106599849749414130711001) (3506357108447539973552601) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3506357108447539973552601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3506357108447539973552601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3506357108447539973552601 - (106599849749414130711001 : Int) * 1) * (3506357108447539973552601 : Int) = (3399757258698125842841600 : Int) * 1 * 3506357108447539973552601 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G011082P03LogY ^ 2)) = N3.frac (3399757258698125842841600) (3506357108447539973552601) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3479885413112118240483413662896318656413599084276344837784736966870920154243244412835447046335853403224287283782426969058185472291497483761138614968095027926901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3506357108447539973552601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3374090352680531929908615155021389473177552111884010258530112595084426724451829148995442647391578196503254788315616777321068144626387177035663589992564365721600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3399757258698125842841600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (479090822593100786240945751468344276784812359277763303867689692383999073377552897521566430102595733154113118579289344465488974365423685801912096090251 : Int) * 3506357108447539973552601 * (3374090352680531929908615155021389473177552111884010258530112595084426724451829148995442647391578196503254788315616777321068144626387177035663589992564365721600 : Int) = (479090822593100786240945751468344276784812359277763303867689692383999073377552897521566430102595733154113118579289344465488974365423685801912096090251 : Int) * 3479885413112118240483413662896318656413599084276344837784736966870920154243244412835447046335853403224287283782426969058185472291497483761138614968095027926901 * (3399757258698125842841600 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G011082P03LogY) * q11EdgeS004G011082P03LogP6) / ((1 : Rat) - (q11EdgeS004G011082P03LogY ^ 2))) = N3.frac (479090822593100786240945751468344276784812359277763303867689692383999073377552897521566430102595733154113118579289344465488974365423685801912096090251) (3374090352680531929908615155021389473177552111884010258530112595084426724451829148995442647391578196503254788315616777321068144626387177035663589992564365721600) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3374090352680531929908615155021389473177552111884010258530112595084426724451829148995442647391578196503254788315616777321068144626387177035663589992564365721600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1687045176340265964954307577510694736588776055942005129265056297542213362225914574497721323695789098251627394157808388660534072313193588517831794996282182860800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (479090822593100786240945751468344276784812359277763303867689692383999073377552897521566430102595733154113118579289344465488974365423685801912096090251 : Int) * (1687045176340265964954307577510694736588776055942005129265056297542213362225914574497721323695789098251627394157808388660534072313193588517831794996282182860800 : Int) = (479090822593100786240945751468344276784812359277763303867689692383999073377552897521566430102595733154113118579289344465488974365423685801912096090251 : Int) * 1 * 3374090352680531929908615155021389473177552111884010258530112595084426724451829148995442647391578196503254788315616777321068144626387177035663589992564365721600 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G011082P03LogY) * q11EdgeS004G011082P03LogP6) / ((1 : Rat) - (q11EdgeS004G011082P03LogY ^ 2)))) = N3.frac (479090822593100786240945751468344276784812359277763303867689692383999073377552897521566430102595733154113118579289344465488974365423685801912096090251) (1687045176340265964954307577510694736588776055942005129265056297542213362225914574497721323695789098251627394157808388660534072313193588517831794996282182860800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS004G011082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G011082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G011082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G011082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((386507651763 : Int) * 1099511627776 - (773015303525 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G011082P03LogUp - q11EdgeS004G011082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (773015303525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (773015303525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (773015303525 : Int) = (1 : Int) * 1099511627776 * (773015303525 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G011082P03LogUp - q11EdgeS004G011082P03LogDown) / q11EdgeS004G011082P03LogDown) = N3.frac (1) (773015303525) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (14151607141934841011692564860586236990913435034111442764441175834970341297765535357924870372541101188559062821301040808468894841589437255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1687045176340265964954307577510694736588776055942005129265056297542213362225914574497721323695789098251627394157808388660534072313193588517831794996282182860800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (129902478578200479301481683468323494717335756307534394953409334910750428891395422236324541924575760565375309350151245926861123568115906315873048214713728080281600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-4985930165740659464421406960501142937633704673721228121165017184096524318025460047950455957613440506249269810591095896948162855560724312 : Int) * 1687045176340265964954307577510694736588776055942005129265056297542213362225914574497721323695789098251627394157808388660534072313193588517831794996282182860800 - (479090822593100786240945751468344276784812359277763303867689692383999073377552897521566430102595733154113118579289344465488974365423685801912096090251 : Int) * 14151607141934841011692564860586236990913435034111442764441175834970341297765535357924870372541101188559062821301040808468894841589437255) * (129902478578200479301481683468323494717335756307534394953409334910750428891395422236324541924575760565375309350151245926861123568115906315873048214713728080281600 : Int) = (-45767571172204636319455104397047486428184965682983915773050277457263400584359135801967482244735927823804013455659644756180210658384310875737254380496127368393167 : Int) * 14151607141934841011692564860586236990913435034111442764441175834970341297765535357924870372541101188559062821301040808468894841589437255 * 1687045176340265964954307577510694736588776055942005129265056297542213362225914574497721323695789098251627394157808388660534072313193588517831794996282182860800 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G011082P03LogY * q11EdgeS004G011082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G011082P03LogY) * q11EdgeS004G011082P03LogP6) / ((1 : Rat) - (q11EdgeS004G011082P03LogY ^ 2))))) = N3.frac (-45767571172204636319455104397047486428184965682983915773050277457263400584359135801967482244735927823804013455659644756180210658384310875737254380496127368393167) (129902478578200479301481683468323494717335756307534394953409334910750428891395422236324541924575760565375309350151245926861123568115906315873048214713728080281600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G011082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (129902478578200479301481683468323494717335756307534394953409334910750428891395422236324541924575760565375309350151245926861123568115906315873048214713728080281600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2477693149150857530622132939688177008005824209356964015072046945776947572544010586477747763148799144084459483149552267586920234072034956281147922796511232000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-45767571172204636319455104397047486428184965682983915773050277457263400584359135801967482244735927823804013455659644756180210658384310875737254380496127368393167 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 129902478578200479301481683468323494717335756307534394953409334910750428891395422236324541924575760565375309350151245926861123568115906315873048214713728080281600) * (2477693149150857530622132939688177008005824209356964015072046945776947572544010586477747763148799144084459483149552267586920234072034956281147922796511232000000000000000000000 : Int) = (2561864898228684887094441533383299703720174664458925466458771871222960835011979075328513132875808904462068844455426435867412617490510396044155031415775679131174433436541821613 : Int) * 129902478578200479301481683468323494717335756307534394953409334910750428891395422236324541924575760565375309350151245926861123568115906315873048214713728080281600 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G011082P03LogY * q11EdgeS004G011082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G011082P03LogY) * q11EdgeS004G011082P03LogP6) / ((1 : Rat) - (q11EdgeS004G011082P03LogY ^ 2))))) + ((q11EdgeS004G011082P03LogK : Rat) * L2.lo)) = N3.frac (2561864898228684887094441533383299703720174664458925466458771871222960835011979075328513132875808904462068844455426435867412617490510396044155031415775679131174433436541821613) (2477693149150857530622132939688177008005824209356964015072046945776947572544010586477747763148799144084459483149552267586920234072034956281147922796511232000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (14151607141934841011692564860586236990913435034111442764441175834970341297765535357924870372541101188559062821301040808468894841589437255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1687045176340265964954307577510694736588776055942005129265056297542213362225914574497721323695789098251627394157808388660534072313193588517831794996282182860800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (129902478578200479301481683468323494717335756307534394953409334910750428891395422236324541924575760565375309350151245926861123568115906315873048214713728080281600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-4985930165740659464421406960501142937633704673721228121165017184096524318025460047950455957613440506249269810591095896948162855560724312 : Int) * 1687045176340265964954307577510694736588776055942005129265056297542213362225914574497721323695789098251627394157808388660534072313193588517831794996282182860800 + (479090822593100786240945751468344276784812359277763303867689692383999073377552897521566430102595733154113118579289344465488974365423685801912096090251 : Int) * 14151607141934841011692564860586236990913435034111442764441175834970341297765535357924870372541101188559062821301040808468894841589437255) * (129902478578200479301481683468323494717335756307534394953409334910750428891395422236324541924575760565375309350151245926861123568115906315873048214713728080281600 : Int) = (-45767571098424649640117583315941840702059947058122812444274728661639187957223278501824336026414697588004270549926224494969651610699008823462006767001664570494513 : Int) * 14151607141934841011692564860586236990913435034111442764441175834970341297765535357924870372541101188559062821301040808468894841589437255 * 1687045176340265964954307577510694736588776055942005129265056297542213362225914574497721323695789098251627394157808388660534072313193588517831794996282182860800 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G011082P03LogY * q11EdgeS004G011082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G011082P03LogY) * q11EdgeS004G011082P03LogP6) / ((1 : Rat) - (q11EdgeS004G011082P03LogY ^ 2))))) = N3.frac (-45767571098424649640117583315941840702059947058122812444274728661639187957223278501824336026414697588004270549926224494969651610699008823462006767001664570494513) (129902478578200479301481683468323494717335756307534394953409334910750428891395422236324541924575760565375309350151245926861123568115906315873048214713728080281600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (129902478578200479301481683468323494717335756307534394953409334910750428891395422236324541924575760565375309350151245926861123568115906315873048214713728080281600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (773015303525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (129902478578200479301481683468323494717335756307534394953409334910750428891395422236324541924575760565375309350151245926861123568115906315873048214713728080281600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-45767571098424649640117583315941840702059947058122812444274728661639187957223278501824336026414697588004270549926224494969651610699008823462006767001664570494513 : Int) * 773015303525 + (1 : Int) * 129902478578200479301481683468323494717335756307534394953409334910750428891395422236324541924575760565375309350151245926861123568115906315873048214713728080281600) * (129902478578200479301481683468323494717335756307534394953409334910750428891395422236324541924575760565375309350151245926861123568115906315873048214713728080281600 : Int) = (-45767571098256603188791410679544187071961559033176193705459722877626227351831555602050460657410469772352144763552226577487541506536228337235777231352869604789809 : Int) * 129902478578200479301481683468323494717335756307534394953409334910750428891395422236324541924575760565375309350151245926861123568115906315873048214713728080281600 * 773015303525 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G011082P03LogY * q11EdgeS004G011082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G011082P03LogY) * q11EdgeS004G011082P03LogP6) / ((1 : Rat) - (q11EdgeS004G011082P03LogY ^ 2))))) + ((q11EdgeS004G011082P03LogUp - q11EdgeS004G011082P03LogDown) / q11EdgeS004G011082P03LogDown)) = N3.frac (-45767571098256603188791410679544187071961559033176193705459722877626227351831555602050460657410469772352144763552226577487541506536228337235777231352869604789809) (129902478578200479301481683468323494717335756307534394953409334910750428891395422236324541924575760565375309350151245926861123568115906315873048214713728080281600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G011082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (129902478578200479301481683468323494717335756307534394953409334910750428891395422236324541924575760565375309350151245926861123568115906315873048214713728080281600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2477693149150857530622132939688177008005824209356964015072046945776947572544010586477747763148799144084459483149552267586920234072034956281147922796511232000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-45767571098256603188791410679544187071961559033176193705459722877626227351831555602050460657410469772352144763552226577487541506536228337235777231352869604789809 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 129902478578200479301481683468323494717335756307534394953409334910750428891395422236324541924575760565375309350151245926861123568115906315873048214713728080281600) * (2477693149150857530622132939688177008005824209356964015072046945776947572544010586477747763148799144084459483149552267586920234072034956281147922796511232000000000000000000000 : Int) = (2561864899639131686008845423509713055061925191206521616991021819576770993215760181700173793526219535564144760287117599880768249710747842454433340213220777554848141330474687827 : Int) * 129902478578200479301481683468323494717335756307534394953409334910750428891395422236324541924575760565375309350151245926861123568115906315873048214713728080281600 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G011082P03LogY * q11EdgeS004G011082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G011082P03LogY) * q11EdgeS004G011082P03LogP6) / ((1 : Rat) - (q11EdgeS004G011082P03LogY ^ 2))))) + ((q11EdgeS004G011082P03LogUp - q11EdgeS004G011082P03LogDown) / q11EdgeS004G011082P03LogDown)) + ((q11EdgeS004G011082P03LogK : Rat) * L2.hi)) = N3.frac (2561864899639131686008845423509713055061925191206521616991021819576770993215760181700173793526219535564144760287117599880768249710747842454433340213220777554848141330474687827) (2477693149150857530622132939688177008005824209356964015072046945776947572544010586477747763148799144084459483149552267586920234072034956281147922796511232000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2477693149150857530622132939688177008005824209356964015072046945776947572544010586477747763148799144084459483149552267586920234072034956281147922796511232000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1136864040391 : Int) * 2477693149150857530622132939688177008005824209356964015072046945776947572544010586477747763148799144084459483149552267586920234072034956281147922796511232000000000000000000000 ≤ (2561864898228684887094441533383299703720174664458925466458771871222960835011979075328513132875808904462068844455426435867412617490510396044155031415775679131174433436541821613 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 873416259493123707702068796736903820626575749943238783387207540953831563134965246967737114223410249025699745298792479066810846384458508481239876856303022406659882009847922688 rfl
  have hInt115 : (2561864898228684887094441533383299703720174664458925466458771871222960835011979075328513132875808904462068844455426435867412617490510396044155031415775679131174433436541821613 : Int) * 1099511627776 < ((1136864040391 : Int)+1) * 2477693149150857530622132939688177008005824209356964015072046945776947572544010586477747763148799144084459483149552267586920234072034956281147922796511232000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1604276889657733822920064142951273187379248459413725231684839404823116009409045339510010648925388895058759737850759788520109387687576447799908045940208209593340117990152077311 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G011082P03LogY * q11EdgeS004G011082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G011082P03LogY) * q11EdgeS004G011082P03LogP6) / ((1 : Rat) - (q11EdgeS004G011082P03LogY ^ 2))))) + ((q11EdgeS004G011082P03LogK : Rat) * L2.lo))) = N3.frac (1136864040391) 1099511627776 := root129_rdn_cert (1136864040391 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2477693149150857530622132939688177008005824209356964015072046945776947572544010586477747763148799144084459483149552267586920234072034956281147922796511232000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1136864041018 : Int)-1) * 2477693149150857530622132939688177008005824209356964015072046945776947572544010586477747763148799144084459483149552267586920234072034956281147922796511232000000000000000000000 < (2561864899639131686008845423509713055061925191206521616991021819576770993215760181700173793526219535564144760287117599880768249710747842454433340213220777554848141330474687827 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 640160656881080463846246898325612142535491259269434846475558102908095735283156339934181268934089080982783884919917156105611949085247119545881444046282050758326367430222282751 rfl
  have hInt119 : (2561864899639131686008845423509713055061925191206521616991021819576770993215760181700173793526219535564144760287117599880768249710747842454433340213220777554848141330474687827 : Int) * 1099511627776 ≤ (1136864041018 : Int) * 2477693149150857530622132939688177008005824209356964015072046945776947572544010586477747763148799144084459483149552267586920234072034956281147922796511232000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1837532492269777066775886041362564865470332950087529168596488842868851837260854246543566494214710063101675598229635111481308284986787836735266478750229181241673632569777717248 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G011082P03LogY * q11EdgeS004G011082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G011082P03LogY) * q11EdgeS004G011082P03LogP6) / ((1 : Rat) - (q11EdgeS004G011082P03LogY ^ 2))))) + ((q11EdgeS004G011082P03LogUp - q11EdgeS004G011082P03LogDown) / q11EdgeS004G011082P03LogDown)) + ((q11EdgeS004G011082P03LogK : Rat) * L2.hi))) = N3.frac (1136864041018) 1099511627776 := root129_rup_cert (1136864041018 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G011082P03LogPositive.lo = N3.frac (1136864040391) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G011082P03LogPositive.hi = N3.frac (568432020509) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1136864040391 : Int) * 1099511627776 = (1136864040391 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G011082P03LogY * q11EdgeS004G011082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G011082P03LogY) * q11EdgeS004G011082P03LogP6) / ((1 : Rat) - (q11EdgeS004G011082P03LogY ^ 2))))) + ((q11EdgeS004G011082P03LogK : Rat) * L2.lo))) = q11EdgeS004G011082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1136864041018 : Int) * 549755813888 = (568432020509 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G011082P03LogY * q11EdgeS004G011082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G011082P03LogY) * q11EdgeS004G011082P03LogP6) / ((1 : Rat) - (q11EdgeS004G011082P03LogY ^ 2))))) + ((q11EdgeS004G011082P03LogUp - q11EdgeS004G011082P03LogDown) / q11EdgeS004G011082P03LogDown)) + ((q11EdgeS004G011082P03LogK : Rat) * L2.hi))) = q11EdgeS004G011082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G011082P03LogValue : QI := ⟨((1136864040391 : Rat) / 1099511627776), ((568432020509 : Rat) / 549755813888)⟩
theorem q11EdgeS004G011082P03LogValue_exact : logI q11EdgeS004G011082P03LogArgument = q11EdgeS004G011082P03LogValue := by
  refine q11LogI082_exact q11EdgeS004G011082P03LogArgument q11EdgeS004G011082P03LogK q11EdgeS004G011082P03LogPositive q11EdgeS004G011082P03LogValue q11EdgeS004G011082P03LogK_exact q11EdgeS004G011082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G011082P03LogArgument = N3.frac (5383754523385676448854621087553694967371041) (1914418987747593468665379102462880126562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1914418987747593468665379102462880126562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1914418987747593468665379102462880126562499 rfl
  have hInt7 : (0 : Int) * 1914418987747593468665379102462880126562500 < (5383754523385676448854621087553694967371041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5383754523385676448854621087553694967371040 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G011082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G011082P03LogPositive.lo = N3.frac (1136864040391) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G011082P03LogPositive.hi = N3.frac (568432020509) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G011082P03LogValue.lo = N3.frac (1136864040391) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G011082P03LogValue.hi = N3.frac (568432020509) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1136864040391 : Int) * 1099511627776 = (1136864040391 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G011082P03LogPositive.lo = q11EdgeS004G011082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (568432020509 : Int) * 549755813888 = (568432020509 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G011082P03LogPositive.hi = q11EdgeS004G011082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G011082P03AtanMagnitude : Rat := ((707721220897478024357 : Rat) / 311970544337500000000)
def q11EdgeS004G011082P03AtanReduced : Rat := ((311970544337500000000 : Rat) / 707721220897478024357)
def q11EdgeS004G011082P03AtanRatio : Rat := ((-83780132222478024357 : Rat) / 1727412986132456048714)
def q11EdgeS004G011082P03AtanDown : Rat := ((-53326697377 : Rat) / 1099511627776)
def q11EdgeS004G011082P03AtanUp : Rat := ((-1666459293 : Rat) / 34359738368)
def q11EdgeS004G011082P03AtanIndex : Nat := 2
theorem q11EdgeS004G011082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G011082P03AtanArgument = q11EdgeS004G011082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS004G011082P03AtanArgument = N3.frac (707721220897478024357) (311970544337500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (311970544337500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 311970544337499999999 rfl
  have hInt5 : (0 : Int) * 311970544337500000000 ≤ (707721220897478024357 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 707721220897478024357 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G011082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G011082P03AtanMagnitude = N3.frac (707721220897478024357) (311970544337500000000) := rfl
  have hInt8 : (311970544337500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (311970544337500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (707721220897478024357 : Int) * 311970544337500000000 = (707721220897478024357 : Int) * 311970544337500000000 := rfl
  have hBridge11 : q11EdgeS004G011082P03AtanArgument = q11EdgeS004G011082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G011082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS004G011082P03AtanMagnitude = q11EdgeS004G011082P03AtanReduced := by
  have hBridge1 : q11EdgeS004G011082P03AtanMagnitude = N3.frac (707721220897478024357) (311970544337500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (311970544337500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 311970544337499999999 rfl
  have hInt5 : (1 : Int) * 311970544337500000000 < (707721220897478024357 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 395750676559978024356 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G011082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (311970544337500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (707721220897478024357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (707721220897478024357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 311970544337500000000 * (707721220897478024357 : Int) = (311970544337500000000 : Int) * 1 * (707721220897478024357 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G011082P03AtanMagnitude) = N3.frac (311970544337500000000) (707721220897478024357) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G011082P03AtanReduced = N3.frac (311970544337500000000) (707721220897478024357) := rfl
  have hInt14 : (707721220897478024357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (707721220897478024357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (311970544337500000000 : Int) * 707721220897478024357 = (311970544337500000000 : Int) * 707721220897478024357 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G011082P03AtanMagnitude) = q11EdgeS004G011082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G011082P03AtanIndex_exact : atIdx q11EdgeS004G011082P03AtanReduced = q11EdgeS004G011082P03AtanIndex := by
  have hBridge1 : q11EdgeS004G011082P03AtanReduced = N3.frac (311970544337500000000) (707721220897478024357) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (707721220897478024357 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 707721220897478024356 rfl
  have hInt12 : (1 : Int) * 707721220897478024357 ≤ (311970544337500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1788043133802521975643 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G011082P03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (707721220897478024357 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 707721220897478024356 rfl
  have hInt24 : (3 : Int) * 707721220897478024357 ≤ (311970544337500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 372600692007565926929 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G011082P03AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (707721220897478024357 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 707721220897478024356 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (311970544337500000000 : Int) * 8 < (5 : Int) * 707721220897478024357 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1042841749787390121784 rfl
  have hBridge37 : q11EdgeS004G011082P03AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G011082P03AtanIndex]
theorem q11EdgeS004G011082P03AtanRatio_exact : (q11EdgeS004G011082P03AtanReduced - (q11EdgeS004G011082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS004G011082P03AtanReduced * ((q11EdgeS004G011082P03AtanIndex : Rat) / 4)) = q11EdgeS004G011082P03AtanRatio := by
  have hBridge1 : q11EdgeS004G011082P03AtanReduced = N3.frac (311970544337500000000) (707721220897478024357) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G011082P03AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G011082P03AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G011082P03AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G011082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (707721220897478024357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1415442441794956048714 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((311970544337500000000 : Int) * 2 - (1 : Int) * 707721220897478024357) * (1415442441794956048714 : Int) = (-83780132222478024357 : Int) * 707721220897478024357 * 2 := rfl
  have hBridge16 : (q11EdgeS004G011082P03AtanReduced - ((q11EdgeS004G011082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (-83780132222478024357) (1415442441794956048714) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (707721220897478024357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (707721220897478024357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (311970544337500000000 : Int) * (1 : Int) * (707721220897478024357 : Int) = (155985272168750000000 : Int) * 707721220897478024357 * 2 := rfl
  have hBridge22 : (q11EdgeS004G011082P03AtanReduced * ((q11EdgeS004G011082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (155985272168750000000) (707721220897478024357) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (707721220897478024357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (707721220897478024357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 707721220897478024357 + (155985272168750000000 : Int) * 1) * (707721220897478024357 : Int) = (863706493066228024357 : Int) * 1 * 707721220897478024357 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G011082P03AtanReduced * ((q11EdgeS004G011082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (863706493066228024357) (707721220897478024357) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1415442441794956048714 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (707721220897478024357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1727412986132456048714 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (863706493066228024357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-83780132222478024357 : Int) * 707721220897478024357 * (1727412986132456048714 : Int) = (-83780132222478024357 : Int) * 1415442441794956048714 * (863706493066228024357 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G011082P03AtanReduced - ((q11EdgeS004G011082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G011082P03AtanReduced * ((q11EdgeS004G011082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-83780132222478024357) (1727412986132456048714) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G011082P03AtanRatio = N3.frac (-83780132222478024357) (1727412986132456048714) := rfl
  have hInt35 : (1727412986132456048714 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1727412986132456048714 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-83780132222478024357 : Int) * 1727412986132456048714 = (-83780132222478024357 : Int) * 1727412986132456048714 := rfl
  have hBridge38 : ((q11EdgeS004G011082P03AtanReduced - ((q11EdgeS004G011082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G011082P03AtanReduced * ((q11EdgeS004G011082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G011082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G011082P03AtanDown_exact : rdn q11EdgeS004G011082P03AtanRatio = q11EdgeS004G011082P03AtanDown := by
  have hBridge1 : q11EdgeS004G011082P03AtanRatio = N3.frac (-83780132222478024357) (1727412986132456048714) := rfl
  have hInt2 : 0 < (1727412986132456048714 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-53326697377 : Int) * 1727412986132456048714 ≤ (-83780132222478024357 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1360060210371002283146 rfl
  have hInt4 : (-83780132222478024357 : Int) * 1099511627776 < ((-53326697377 : Int)+1) * 1727412986132456048714 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 367352775761453765567 rfl
  have hBridge5 : (rdn q11EdgeS004G011082P03AtanRatio) = N3.frac (-53326697377) 1099511627776 := root129_rdn_cert (-53326697377 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G011082P03AtanDown = N3.frac (-53326697377) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-53326697377 : Int) * 1099511627776 = (-53326697377 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G011082P03AtanRatio) = q11EdgeS004G011082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G011082P03AtanUp_exact : rup q11EdgeS004G011082P03AtanRatio = q11EdgeS004G011082P03AtanUp := by
  have hBridge1 : q11EdgeS004G011082P03AtanRatio = N3.frac (-83780132222478024357) (1727412986132456048714) := rfl
  have hInt2 : 0 < (1727412986132456048714 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-53326697376 : Int)-1) * 1727412986132456048714 < (-83780132222478024357 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1360060210371002283145 rfl
  have hInt4 : (-83780132222478024357 : Int) * 1099511627776 ≤ (-53326697376 : Int) * 1727412986132456048714 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 367352775761453765568 rfl
  have hBridge5 : (rup q11EdgeS004G011082P03AtanRatio) = N3.frac (-53326697376) 1099511627776 := root129_rup_cert (-53326697376 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G011082P03AtanUp = N3.frac (-1666459293) (34359738368) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-53326697376 : Int) * 34359738368 = (-1666459293 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G011082P03AtanRatio) = q11EdgeS004G011082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G011082P03AtanH0 : Rat := ((8940490029450041423256621468867361281872772670504997627760278092831986845398855435684595794363441804620800077727321844328453 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS004G011082P03AtanH1 : Rat := ((2463588923877939332806967949342169012160412832404407954319980481324032736330933274559095174954451003 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G011082P03AtanH2 : Rat := ((1222371490298105172323431141009136659881590060231278572090191811513141569413 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G011082P03AtanH3 : Rat := ((144424455833422424805531868879993437109004719716799 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G011082P03AtanH4 : Rat := ((13272590385882677673646775 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G011082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G011082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G011082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G011082P03AtanP1 : Rat := ((2843736653138138680129 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G011082P03AtanP2 : Rat := ((8086838152401302464778842431421782179456641 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G011082P03AtanP3 : Rat := ((22996838061979488932820392635570824689664139823133646406123786689 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G011082P03AtanP4 : Rat := ((65396951303133311269491402101873797535528570093892337906105725277975736113209999002881 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G011082P03AtanP5 : Rat := ((185971707424210159539785983026360621743550127293968182396595072628703734850020871470152182080956387408451649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G011082P03AtanP6 : Rat := ((528854560848908536463183953446836119006398516630706859400125493532628646027591838427028418624534666419314236222206302612373582721 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G011082P03AtanH6_exact : hsum (-q11EdgeS004G011082P03AtanDown ^ 2) 6 0 = q11EdgeS004G011082P03AtanH6 := by
  have hBridge1 : q11EdgeS004G011082P03AtanDown = N3.frac (-53326697377) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-53326697377 : Int) * (-53326697377 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2843736653138138680129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G011082P03AtanDown * q11EdgeS004G011082P03AtanDown) = N3.frac (2843736653138138680129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P03AtanDown ^ 2) = (q11EdgeS004G011082P03AtanDown * q11EdgeS004G011082P03AtanDown) := pow_two q11EdgeS004G011082P03AtanDown
  have hBridge8 : (q11EdgeS004G011082P03AtanDown ^ 2) = N3.frac (2843736653138138680129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G011082P03AtanDown ^ 2)) = N3.frac (-2843736653138138680129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2843736653138138680129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G011082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G011082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G011082P03AtanH5_exact : hsum (-q11EdgeS004G011082P03AtanDown ^ 2) 5 1 = q11EdgeS004G011082P03AtanH5 := by
  have hBridge1 : q11EdgeS004G011082P03AtanDown = N3.frac (-53326697377) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-53326697377 : Int) * (-53326697377 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2843736653138138680129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G011082P03AtanDown * q11EdgeS004G011082P03AtanDown) = N3.frac (2843736653138138680129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P03AtanDown ^ 2) = (q11EdgeS004G011082P03AtanDown * q11EdgeS004G011082P03AtanDown) := pow_two q11EdgeS004G011082P03AtanDown
  have hBridge8 : (q11EdgeS004G011082P03AtanDown ^ 2) = N3.frac (2843736653138138680129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G011082P03AtanDown ^ 2)) = N3.frac (-2843736653138138680129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2843736653138138680129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G011082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G011082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2843736653138138680129 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G011082P03AtanDown ^ 2)) * q11EdgeS004G011082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G011082P03AtanDown ^ 2)) * q11EdgeS004G011082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G011082P03AtanDown ^ 2)) * q11EdgeS004G011082P03AtanH6)) = q11EdgeS004G011082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G011082P03AtanDown ^ 2) 5 0 q11EdgeS004G011082P03AtanH6 q11EdgeS004G011082P03AtanH5 q11EdgeS004G011082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_312979b337831be7 : q11EdgeS004G011082P03AtanH4 = N3.frac (13272590385882677673646775) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G011082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082P03AtanH4_exact : hsum (-q11EdgeS004G011082P03AtanDown ^ 2) 4 2 = q11EdgeS004G011082P03AtanH4 := by
  have hBridge1 : q11EdgeS004G011082P03AtanDown = N3.frac (-53326697377) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-53326697377 : Int) * (-53326697377 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2843736653138138680129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G011082P03AtanDown * q11EdgeS004G011082P03AtanDown) = N3.frac (2843736653138138680129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P03AtanDown ^ 2) = (q11EdgeS004G011082P03AtanDown * q11EdgeS004G011082P03AtanDown) := pow_two q11EdgeS004G011082P03AtanDown
  have hBridge8 : (q11EdgeS004G011082P03AtanDown ^ 2) = N3.frac (2843736653138138680129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G011082P03AtanDown ^ 2)) = N3.frac (-2843736653138138680129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2843736653138138680129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G011082P03AtanH4 = N3.frac (13272590385882677673646775) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_312979b337831be7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G011082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2843736653138138680129 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-2843736653138138680129 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G011082P03AtanDown ^ 2)) * q11EdgeS004G011082P03AtanH5) = N3.frac (-2843736653138138680129) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-2843736653138138680129 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13272590385882677673646775 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G011082P03AtanDown ^ 2)) * q11EdgeS004G011082P03AtanH5)) = N3.frac (13272590385882677673646775) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13272590385882677673646775 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13272590385882677673646775 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G011082P03AtanDown ^ 2)) * q11EdgeS004G011082P03AtanH5)) = q11EdgeS004G011082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G011082P03AtanDown ^ 2) 4 1 q11EdgeS004G011082P03AtanH5 q11EdgeS004G011082P03AtanH4 q11EdgeS004G011082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_2234b57a860a4971 : q11EdgeS004G011082P03AtanH3 = N3.frac (144424455833422424805531868879993437109004719716799) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G011082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082P03AtanH3_exact : hsum (-q11EdgeS004G011082P03AtanDown ^ 2) 3 3 = q11EdgeS004G011082P03AtanH3 := by
  have hBridge1 : q11EdgeS004G011082P03AtanDown = N3.frac (-53326697377) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-53326697377 : Int) * (-53326697377 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2843736653138138680129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G011082P03AtanDown * q11EdgeS004G011082P03AtanDown) = N3.frac (2843736653138138680129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P03AtanDown ^ 2) = (q11EdgeS004G011082P03AtanDown * q11EdgeS004G011082P03AtanDown) := pow_two q11EdgeS004G011082P03AtanDown
  have hBridge8 : (q11EdgeS004G011082P03AtanDown ^ 2) = N3.frac (2843736653138138680129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G011082P03AtanDown ^ 2)) = N3.frac (-2843736653138138680129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2843736653138138680129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G011082P03AtanH3 = N3.frac (144424455833422424805531868879993437109004719716799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2234b57a860a4971
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G011082P03AtanH4 = N3.frac (13272590385882677673646775) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_312979b337831be7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2843736653138138680129 : Int) * (13272590385882677673646775 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-37743751762423442376132794131225976704657433975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G011082P03AtanDown ^ 2)) * q11EdgeS004G011082P03AtanH4) = N3.frac (-37743751762423442376132794131225976704657433975) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-37743751762423442376132794131225976704657433975 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144424455833422424805531868879993437109004719716799 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G011082P03AtanDown ^ 2)) * q11EdgeS004G011082P03AtanH4)) = N3.frac (144424455833422424805531868879993437109004719716799) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144424455833422424805531868879993437109004719716799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144424455833422424805531868879993437109004719716799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G011082P03AtanDown ^ 2)) * q11EdgeS004G011082P03AtanH4)) = q11EdgeS004G011082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G011082P03AtanDown ^ 2) 3 2 q11EdgeS004G011082P03AtanH4 q11EdgeS004G011082P03AtanH3 q11EdgeS004G011082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_3ebed7bdd9449dd4 : q11EdgeS004G011082P03AtanH2 = N3.frac (1222371490298105172323431141009136659881590060231278572090191811513141569413) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G011082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082P03AtanH2_exact : hsum (-q11EdgeS004G011082P03AtanDown ^ 2) 2 4 = q11EdgeS004G011082P03AtanH2 := by
  have hBridge1 : q11EdgeS004G011082P03AtanDown = N3.frac (-53326697377) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-53326697377 : Int) * (-53326697377 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2843736653138138680129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G011082P03AtanDown * q11EdgeS004G011082P03AtanDown) = N3.frac (2843736653138138680129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P03AtanDown ^ 2) = (q11EdgeS004G011082P03AtanDown * q11EdgeS004G011082P03AtanDown) := pow_two q11EdgeS004G011082P03AtanDown
  have hBridge8 : (q11EdgeS004G011082P03AtanDown ^ 2) = N3.frac (2843736653138138680129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G011082P03AtanDown ^ 2)) = N3.frac (-2843736653138138680129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2843736653138138680129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G011082P03AtanH2 = N3.frac (1222371490298105172323431141009136659881590060231278572090191811513141569413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3ebed7bdd9449dd4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G011082P03AtanH3 = N3.frac (144424455833422424805531868879993437109004719716799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2234b57a860a4971
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2843736653138138680129 : Int) * (144424455833422424805531868879993437109004719716799 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-410705118663033615558805401141174317371256060705073177616257196528787071 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G011082P03AtanDown ^ 2)) * q11EdgeS004G011082P03AtanH3) = N3.frac (-410705118663033615558805401141174317371256060705073177616257196528787071) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-410705118663033615558805401141174317371256060705073177616257196528787071 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1222371490298105172323431141009136659881590060231278572090191811513141569413 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G011082P03AtanDown ^ 2)) * q11EdgeS004G011082P03AtanH3)) = N3.frac (1222371490298105172323431141009136659881590060231278572090191811513141569413) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1222371490298105172323431141009136659881590060231278572090191811513141569413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1222371490298105172323431141009136659881590060231278572090191811513141569413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G011082P03AtanDown ^ 2)) * q11EdgeS004G011082P03AtanH3)) = q11EdgeS004G011082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G011082P03AtanDown ^ 2) 2 3 q11EdgeS004G011082P03AtanH3 q11EdgeS004G011082P03AtanH2 q11EdgeS004G011082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_9438471ee5cb80df : q11EdgeS004G011082P03AtanH1 = N3.frac (2463588923877939332806967949342169012160412832404407954319980481324032736330933274559095174954451003) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G011082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082P03AtanH1_exact : hsum (-q11EdgeS004G011082P03AtanDown ^ 2) 1 5 = q11EdgeS004G011082P03AtanH1 := by
  have hBridge1 : q11EdgeS004G011082P03AtanDown = N3.frac (-53326697377) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-53326697377 : Int) * (-53326697377 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2843736653138138680129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G011082P03AtanDown * q11EdgeS004G011082P03AtanDown) = N3.frac (2843736653138138680129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P03AtanDown ^ 2) = (q11EdgeS004G011082P03AtanDown * q11EdgeS004G011082P03AtanDown) := pow_two q11EdgeS004G011082P03AtanDown
  have hBridge8 : (q11EdgeS004G011082P03AtanDown ^ 2) = N3.frac (2843736653138138680129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G011082P03AtanDown ^ 2)) = N3.frac (-2843736653138138680129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2843736653138138680129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G011082P03AtanH1 = N3.frac (2463588923877939332806967949342169012160412832404407954319980481324032736330933274559095174954451003) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9438471ee5cb80df
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G011082P03AtanH2 = N3.frac (1222371490298105172323431141009136659881590060231278572090191811513141569413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3ebed7bdd9449dd4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2843736653138138680129 : Int) * (1222371490298105172323431141009136659881590060231278572090191811513141569413 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-3476102610711812359282121283663680205710890917525994968852575710631046945706560717426035457294277 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G011082P03AtanDown ^ 2)) * q11EdgeS004G011082P03AtanH2) = N3.frac (-3476102610711812359282121283663680205710890917525994968852575710631046945706560717426035457294277) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-3476102610711812359282121283663680205710890917525994968852575710631046945706560717426035457294277 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2463588923877939332806967949342169012160412832404407954319980481324032736330933274559095174954451003 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G011082P03AtanDown ^ 2)) * q11EdgeS004G011082P03AtanH2)) = N3.frac (2463588923877939332806967949342169012160412832404407954319980481324032736330933274559095174954451003) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2463588923877939332806967949342169012160412832404407954319980481324032736330933274559095174954451003 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2463588923877939332806967949342169012160412832404407954319980481324032736330933274559095174954451003 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G011082P03AtanDown ^ 2)) * q11EdgeS004G011082P03AtanH2)) = q11EdgeS004G011082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G011082P03AtanDown ^ 2) 1 4 q11EdgeS004G011082P03AtanH2 q11EdgeS004G011082P03AtanH1 q11EdgeS004G011082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d93c7eafe455e9a8 : q11EdgeS004G011082P03AtanH0 = N3.frac (8940490029450041423256621468867361281872772670504997627760278092831986845398855435684595794363441804620800077727321844328453) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G011082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082P03AtanH0_exact : hsum (-q11EdgeS004G011082P03AtanDown ^ 2) 0 6 = q11EdgeS004G011082P03AtanH0 := by
  have hBridge1 : q11EdgeS004G011082P03AtanDown = N3.frac (-53326697377) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-53326697377 : Int) * (-53326697377 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2843736653138138680129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G011082P03AtanDown * q11EdgeS004G011082P03AtanDown) = N3.frac (2843736653138138680129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P03AtanDown ^ 2) = (q11EdgeS004G011082P03AtanDown * q11EdgeS004G011082P03AtanDown) := pow_two q11EdgeS004G011082P03AtanDown
  have hBridge8 : (q11EdgeS004G011082P03AtanDown ^ 2) = N3.frac (2843736653138138680129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G011082P03AtanDown ^ 2)) = N3.frac (-2843736653138138680129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2843736653138138680129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G011082P03AtanH0 = N3.frac (8940490029450041423256621468867361281872772670504997627760278092831986845398855435684595794363441804620800077727321844328453) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d93c7eafe455e9a8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G011082P03AtanH1 = N3.frac (2463588923877939332806967949342169012160412832404407954319980481324032736330933274559095174954451003) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9438471ee5cb80df
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2843736653138138680129 : Int) * (2463588923877939332806967949342169012160412832404407954319980481324032736330933274559095174954451003 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-7005798121096839901138462123074862679657901648261844197956577581357164889499303707125354752235781304604413158248220219387 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G011082P03AtanDown ^ 2)) * q11EdgeS004G011082P03AtanH1) = N3.frac (-7005798121096839901138462123074862679657901648261844197956577581357164889499303707125354752235781304604413158248220219387) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-7005798121096839901138462123074862679657901648261844197956577581357164889499303707125354752235781304604413158248220219387 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8940490029450041423256621468867361281872772670504997627760278092831986845398855435684595794363441804620800077727321844328453 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G011082P03AtanDown ^ 2)) * q11EdgeS004G011082P03AtanH1)) = N3.frac (8940490029450041423256621468867361281872772670504997627760278092831986845398855435684595794363441804620800077727321844328453) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8940490029450041423256621468867361281872772670504997627760278092831986845398855435684595794363441804620800077727321844328453 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8940490029450041423256621468867361281872772670504997627760278092831986845398855435684595794363441804620800077727321844328453 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G011082P03AtanDown ^ 2)) * q11EdgeS004G011082P03AtanH1)) = q11EdgeS004G011082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G011082P03AtanDown ^ 2) 0 5 q11EdgeS004G011082P03AtanH1 q11EdgeS004G011082P03AtanH0 q11EdgeS004G011082P03AtanH1_exact hBridge33
theorem q11EdgeS004G011082P03AtanP0_exact : (q11EdgeS004G011082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G011082P03AtanP0 := by
  have hBridge1 : q11EdgeS004G011082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G011082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_0ab7a86e7dec6749 : q11EdgeS004G011082P03AtanP1 = N3.frac (2843736653138138680129) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G011082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082P03AtanP1_exact : (q11EdgeS004G011082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G011082P03AtanP1 := by
  have hBridge1 : q11EdgeS004G011082P03AtanP1 = N3.frac (2843736653138138680129) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0ab7a86e7dec6749
  have hBridge2 : q11EdgeS004G011082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G011082P03AtanDown = N3.frac (-53326697377) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-53326697377 : Int) * (-53326697377 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2843736653138138680129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G011082P03AtanDown * q11EdgeS004G011082P03AtanDown) = N3.frac (2843736653138138680129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082P03AtanDown ^ 2) = (q11EdgeS004G011082P03AtanDown * q11EdgeS004G011082P03AtanDown) := pow_two q11EdgeS004G011082P03AtanDown
  have hBridge10 : (q11EdgeS004G011082P03AtanDown ^ 2) = N3.frac (2843736653138138680129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2843736653138138680129 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2843736653138138680129 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G011082P03AtanP0 * (q11EdgeS004G011082P03AtanDown ^ 2)) = N3.frac (2843736653138138680129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2843736653138138680129 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2843736653138138680129 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G011082P03AtanP0 * (q11EdgeS004G011082P03AtanDown ^ 2)) = q11EdgeS004G011082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082P03AtanDown ^ 2) 0 q11EdgeS004G011082P03AtanP0 q11EdgeS004G011082P03AtanP1 q11EdgeS004G011082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_2cbf8279278d5879 : q11EdgeS004G011082P03AtanP2 = N3.frac (8086838152401302464778842431421782179456641) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G011082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082P03AtanP2_exact : (q11EdgeS004G011082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G011082P03AtanP2 := by
  have hBridge1 : q11EdgeS004G011082P03AtanP2 = N3.frac (8086838152401302464778842431421782179456641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2cbf8279278d5879
  have hBridge2 : q11EdgeS004G011082P03AtanP1 = N3.frac (2843736653138138680129) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0ab7a86e7dec6749
  have hBridge3 : q11EdgeS004G011082P03AtanDown = N3.frac (-53326697377) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-53326697377 : Int) * (-53326697377 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2843736653138138680129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G011082P03AtanDown * q11EdgeS004G011082P03AtanDown) = N3.frac (2843736653138138680129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082P03AtanDown ^ 2) = (q11EdgeS004G011082P03AtanDown * q11EdgeS004G011082P03AtanDown) := pow_two q11EdgeS004G011082P03AtanDown
  have hBridge10 : (q11EdgeS004G011082P03AtanDown ^ 2) = N3.frac (2843736653138138680129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2843736653138138680129 : Int) * (2843736653138138680129 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (8086838152401302464778842431421782179456641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G011082P03AtanP1 * (q11EdgeS004G011082P03AtanDown ^ 2)) = N3.frac (8086838152401302464778842431421782179456641) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8086838152401302464778842431421782179456641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (8086838152401302464778842431421782179456641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G011082P03AtanP1 * (q11EdgeS004G011082P03AtanDown ^ 2)) = q11EdgeS004G011082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082P03AtanDown ^ 2) 1 q11EdgeS004G011082P03AtanP1 q11EdgeS004G011082P03AtanP2 q11EdgeS004G011082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_2f141a9c8ee2f3ee : q11EdgeS004G011082P03AtanP3 = N3.frac (22996838061979488932820392635570824689664139823133646406123786689) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G011082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082P03AtanP3_exact : (q11EdgeS004G011082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G011082P03AtanP3 := by
  have hBridge1 : q11EdgeS004G011082P03AtanP3 = N3.frac (22996838061979488932820392635570824689664139823133646406123786689) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2f141a9c8ee2f3ee
  have hBridge2 : q11EdgeS004G011082P03AtanP2 = N3.frac (8086838152401302464778842431421782179456641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2cbf8279278d5879
  have hBridge3 : q11EdgeS004G011082P03AtanDown = N3.frac (-53326697377) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-53326697377 : Int) * (-53326697377 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2843736653138138680129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G011082P03AtanDown * q11EdgeS004G011082P03AtanDown) = N3.frac (2843736653138138680129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082P03AtanDown ^ 2) = (q11EdgeS004G011082P03AtanDown * q11EdgeS004G011082P03AtanDown) := pow_two q11EdgeS004G011082P03AtanDown
  have hBridge10 : (q11EdgeS004G011082P03AtanDown ^ 2) = N3.frac (2843736653138138680129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8086838152401302464778842431421782179456641 : Int) * (2843736653138138680129 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (22996838061979488932820392635570824689664139823133646406123786689 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G011082P03AtanP2 * (q11EdgeS004G011082P03AtanDown ^ 2)) = N3.frac (22996838061979488932820392635570824689664139823133646406123786689) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (22996838061979488932820392635570824689664139823133646406123786689 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (22996838061979488932820392635570824689664139823133646406123786689 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G011082P03AtanP2 * (q11EdgeS004G011082P03AtanDown ^ 2)) = q11EdgeS004G011082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082P03AtanDown ^ 2) 2 q11EdgeS004G011082P03AtanP2 q11EdgeS004G011082P03AtanP3 q11EdgeS004G011082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_375e21c2c287a2a0 : q11EdgeS004G011082P03AtanP4 = N3.frac (65396951303133311269491402101873797535528570093892337906105725277975736113209999002881) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G011082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082P03AtanP4_exact : (q11EdgeS004G011082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G011082P03AtanP4 := by
  have hBridge1 : q11EdgeS004G011082P03AtanP4 = N3.frac (65396951303133311269491402101873797535528570093892337906105725277975736113209999002881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_375e21c2c287a2a0
  have hBridge2 : q11EdgeS004G011082P03AtanP3 = N3.frac (22996838061979488932820392635570824689664139823133646406123786689) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2f141a9c8ee2f3ee
  have hBridge3 : q11EdgeS004G011082P03AtanDown = N3.frac (-53326697377) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-53326697377 : Int) * (-53326697377 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2843736653138138680129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G011082P03AtanDown * q11EdgeS004G011082P03AtanDown) = N3.frac (2843736653138138680129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082P03AtanDown ^ 2) = (q11EdgeS004G011082P03AtanDown * q11EdgeS004G011082P03AtanDown) := pow_two q11EdgeS004G011082P03AtanDown
  have hBridge10 : (q11EdgeS004G011082P03AtanDown ^ 2) = N3.frac (2843736653138138680129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (22996838061979488932820392635570824689664139823133646406123786689 : Int) * (2843736653138138680129 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (65396951303133311269491402101873797535528570093892337906105725277975736113209999002881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G011082P03AtanP3 * (q11EdgeS004G011082P03AtanDown ^ 2)) = N3.frac (65396951303133311269491402101873797535528570093892337906105725277975736113209999002881) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (65396951303133311269491402101873797535528570093892337906105725277975736113209999002881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (65396951303133311269491402101873797535528570093892337906105725277975736113209999002881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G011082P03AtanP3 * (q11EdgeS004G011082P03AtanDown ^ 2)) = q11EdgeS004G011082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082P03AtanDown ^ 2) 3 q11EdgeS004G011082P03AtanP3 q11EdgeS004G011082P03AtanP4 q11EdgeS004G011082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_bcc0c813867b9cfd : q11EdgeS004G011082P03AtanP5 = N3.frac (185971707424210159539785983026360621743550127293968182396595072628703734850020871470152182080956387408451649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G011082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082P03AtanP5_exact : (q11EdgeS004G011082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G011082P03AtanP5 := by
  have hBridge1 : q11EdgeS004G011082P03AtanP5 = N3.frac (185971707424210159539785983026360621743550127293968182396595072628703734850020871470152182080956387408451649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_bcc0c813867b9cfd
  have hBridge2 : q11EdgeS004G011082P03AtanP4 = N3.frac (65396951303133311269491402101873797535528570093892337906105725277975736113209999002881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_375e21c2c287a2a0
  have hBridge3 : q11EdgeS004G011082P03AtanDown = N3.frac (-53326697377) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-53326697377 : Int) * (-53326697377 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2843736653138138680129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G011082P03AtanDown * q11EdgeS004G011082P03AtanDown) = N3.frac (2843736653138138680129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082P03AtanDown ^ 2) = (q11EdgeS004G011082P03AtanDown * q11EdgeS004G011082P03AtanDown) := pow_two q11EdgeS004G011082P03AtanDown
  have hBridge10 : (q11EdgeS004G011082P03AtanDown ^ 2) = N3.frac (2843736653138138680129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (65396951303133311269491402101873797535528570093892337906105725277975736113209999002881 : Int) * (2843736653138138680129 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (185971707424210159539785983026360621743550127293968182396595072628703734850020871470152182080956387408451649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G011082P03AtanP4 * (q11EdgeS004G011082P03AtanDown ^ 2)) = N3.frac (185971707424210159539785983026360621743550127293968182396595072628703734850020871470152182080956387408451649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (185971707424210159539785983026360621743550127293968182396595072628703734850020871470152182080956387408451649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (185971707424210159539785983026360621743550127293968182396595072628703734850020871470152182080956387408451649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G011082P03AtanP4 * (q11EdgeS004G011082P03AtanDown ^ 2)) = q11EdgeS004G011082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082P03AtanDown ^ 2) 4 q11EdgeS004G011082P03AtanP4 q11EdgeS004G011082P03AtanP5 q11EdgeS004G011082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_87d292f04f23f6e7 : q11EdgeS004G011082P03AtanP6 = N3.frac (528854560848908536463183953446836119006398516630706859400125493532628646027591838427028418624534666419314236222206302612373582721) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G011082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082P03AtanP6_exact : (q11EdgeS004G011082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G011082P03AtanP6 := by
  have hBridge1 : q11EdgeS004G011082P03AtanP6 = N3.frac (528854560848908536463183953446836119006398516630706859400125493532628646027591838427028418624534666419314236222206302612373582721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_87d292f04f23f6e7
  have hBridge2 : q11EdgeS004G011082P03AtanP5 = N3.frac (185971707424210159539785983026360621743550127293968182396595072628703734850020871470152182080956387408451649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_bcc0c813867b9cfd
  have hBridge3 : q11EdgeS004G011082P03AtanDown = N3.frac (-53326697377) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-53326697377 : Int) * (-53326697377 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2843736653138138680129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G011082P03AtanDown * q11EdgeS004G011082P03AtanDown) = N3.frac (2843736653138138680129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082P03AtanDown ^ 2) = (q11EdgeS004G011082P03AtanDown * q11EdgeS004G011082P03AtanDown) := pow_two q11EdgeS004G011082P03AtanDown
  have hBridge10 : (q11EdgeS004G011082P03AtanDown ^ 2) = N3.frac (2843736653138138680129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (185971707424210159539785983026360621743550127293968182396595072628703734850020871470152182080956387408451649 : Int) * (2843736653138138680129 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (528854560848908536463183953446836119006398516630706859400125493532628646027591838427028418624534666419314236222206302612373582721 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G011082P03AtanP5 * (q11EdgeS004G011082P03AtanDown ^ 2)) = N3.frac (528854560848908536463183953446836119006398516630706859400125493532628646027591838427028418624534666419314236222206302612373582721) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (528854560848908536463183953446836119006398516630706859400125493532628646027591838427028418624534666419314236222206302612373582721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (528854560848908536463183953446836119006398516630706859400125493532628646027591838427028418624534666419314236222206302612373582721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G011082P03AtanP5 * (q11EdgeS004G011082P03AtanDown ^ 2)) = q11EdgeS004G011082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082P03AtanDown ^ 2) 5 q11EdgeS004G011082P03AtanP5 q11EdgeS004G011082P03AtanP6 q11EdgeS004G011082P03AtanP5_exact hBridge19
def q11EdgeS004G011082P03AtanSeries : QI := ⟨((-7492884125395354518076525280801570004852485287756458564093474691762887217976247616359359346162094079408237667259434892230409151111101994082619222531653030161833 : Rat) / (45045 * 2 ^ 520)), ((-7492884125254735159187216249485660186697880641234744530531245718692510439907863696784021723303697793074299122248385435050333161958630059180280752395971655062103 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS004G011082P03AtanShifted : QI := ⟨((6121901313204616066088431255152227350357050036145011792284736321445939934949052353909346988604988760560200289422876649656229589681556941716924345727813286174928032006868663463 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1224380262643605314639880187123131197676472196469820853488269358817726774338585776011721006363699282468788045527203943735005533745290166467764590789208992707283250035257907781 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS004G011082P03AtanPositive : QI := ⟨((3407894333048494071354713538449948493709414366316564458089287106516796656498354554510000183176278187828547319672366675147040309346656252613656163606513996121413733911171294651 : Rat) / (859165191650390625 * 2 ^ 520)), ((17039471665255880863958262312679511961839754842733714367508845325708682145956786728537204132524422873588834987229386621133430471121438125389484521911356361733600479487909069657 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G011082P03AtanValue : QI := ⟨((635303916003 : Rat) / 549755813888), ((158825979001 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_de354afc859c4c70 : q11EdgeS004G011082P03AtanSeries.lo = N3.frac (-7492884125395354518076525280801570004852485287756458564093474691762887217976247616359359346162094079408237667259434892230409151111101994082619222531653030161833) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G011082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e48fe05a03016094 : q11EdgeS004G011082P03AtanSeries.hi = N3.frac (-7492884125254735159187216249485660186697880641234744530531245718692510439907863696784021723303697793074299122248385435050333161958630059180280752395971655062103) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G011082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082P03AtanSeries_exact : atser q11EdgeS004G011082P03AtanRatio = q11EdgeS004G011082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G011082P03AtanRatio q11EdgeS004G011082P03AtanDown q11EdgeS004G011082P03AtanUp q11EdgeS004G011082P03AtanH0 q11EdgeS004G011082P03AtanP6 q11EdgeS004G011082P03AtanSeries
    q11EdgeS004G011082P03AtanDown_exact q11EdgeS004G011082P03AtanUp_exact q11EdgeS004G011082P03AtanH0_exact q11EdgeS004G011082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G011082P03AtanDown = N3.frac (-53326697377) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G011082P03AtanUp = N3.frac (-1666459293) (34359738368) := rfl
  have hBridge6 : q11EdgeS004G011082P03AtanH0 = N3.frac (8940490029450041423256621468867361281872772670504997627760278092831986845398855435684595794363441804620800077727321844328453) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d93c7eafe455e9a8
  have hBridge7 : q11EdgeS004G011082P03AtanP6 = N3.frac (528854560848908536463183953446836119006398516630706859400125493532628646027591838427028418624534666419314236222206302612373582721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_87d292f04f23f6e7
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-53326697377 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53326697376 rfl
  have hBridge11 : q11EdgeS004G011082P03AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-53326697377 : Int) * (8940490029450041423256621468867361281872772670504997627760278092831986845398855435684595794363441804620800077727321844328453 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-476766806202568176718120222881731002030956144015936142261675244157814075410229648680923926746586183467164165984582969917184916921567781 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G011082P03AtanDown * q11EdgeS004G011082P03AtanH0) = N3.frac (-476766806202568176718120222881731002030956144015936142261675244157814075410229648680923926746586183467164165984582969917184916921567781) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G011082P03AtanDown) = N3.frac (53326697377) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-53326697377) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (53326697377 : Int) * (528854560848908536463183953446836119006398516630706859400125493532628646027591838427028418624534666419314236222206302612373582721 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (28202067122835977744724180587341885776367371623027406356828579949437258482034643159873224177369430743588414462889487226672130581432043222817 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G011082P03AtanDown) * q11EdgeS004G011082P03AtanP6) = N3.frac (28202067122835977744724180587341885776367371623027406356828579949437258482034643159873224177369430743588414462889487226672130581432043222817) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (28202067122835977744724180587341885776367371623027406356828579949437258482034643159873224177369430743588414462889487226672130581432043222817 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (28202067122835977744724180587341885776367371623027406356828579949437258482034643159873224177369430743588414462889487226672130581432043222817 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G011082P03AtanDown) * q11EdgeS004G011082P03AtanP6) / (13 : Rat)) = N3.frac (28202067122835977744724180587341885776367371623027406356828579949437258482034643159873224177369430743588414462889487226672130581432043222817) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-476766806202568176718120222881731002030956144015936142261675244157814075410229648680923926746586183467164165984582969917184916921567781 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (28202067122835977744724180587341885776367371623027406356828579949437258482034643159873224177369430743588414462889487226672130581432043222817 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-7492884125395354518076525280801570004852485287756458564093474691762887217976247616359359346162094079408237667259434892230409151111101994082619222531653030161833 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G011082P03AtanDown * q11EdgeS004G011082P03AtanH0) - (((-q11EdgeS004G011082P03AtanDown) * q11EdgeS004G011082P03AtanP6) / (13 : Rat))) = N3.frac (-7492884125395354518076525280801570004852485287756458564093474691762887217976247616359359346162094079408237667259434892230409151111101994082619222531653030161833) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-476766806202568176718120222881731002030956144015936142261675244157814075410229648680923926746586183467164165984582969917184916921567781 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (28202067122835977744724180587341885776367371623027406356828579949437258482034643159873224177369430743588414462889487226672130581432043222817 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-7492884125395354322636200119548244233913913817477190133867589344182961165154188566759158065662016981486794118089279839162696923286955513244754293207593496040023 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G011082P03AtanDown * q11EdgeS004G011082P03AtanH0) + (((-q11EdgeS004G011082P03AtanDown) * q11EdgeS004G011082P03AtanP6) / (13 : Rat))) = N3.frac (-7492884125395354322636200119548244233913913817477190133867589344182961165154188566759158065662016981486794118089279839162696923286955513244754293207593496040023) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-1666459293 : Int) * 1099511627776 - (-53326697377 : Int) * 34359738368) * (1099511627776 : Int) = (1 : Int) * 34359738368 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G011082P03AtanUp - q11EdgeS004G011082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-7492884125395354322636200119548244233913913817477190133867589344182961165154188566759158065662016981486794118089279839162696923286955513244754293207593496040023 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-7492884125254735159187216249485660186697880641234744530531245718692510439907863696784021723303697793074299122248385435050333161958630059180280752395971655062103 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G011082P03AtanDown * q11EdgeS004G011082P03AtanH0) + (((-q11EdgeS004G011082P03AtanDown) * q11EdgeS004G011082P03AtanP6) / (13 : Rat))) + (q11EdgeS004G011082P03AtanUp - q11EdgeS004G011082P03AtanDown)) = N3.frac (-7492884125254735159187216249485660186697880641234744530531245718692510439907863696784021723303697793074299122248385435050333161958630059180280752395971655062103) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G011082P03AtanSeries.lo = N3.frac (-7492884125395354518076525280801570004852485287756458564093474691762887217976247616359359346162094079408237667259434892230409151111101994082619222531653030161833) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_de354afc859c4c70
  have hBridge53 : q11EdgeS004G011082P03AtanSeries.hi = N3.frac (-7492884125254735159187216249485660186697880641234744530531245718692510439907863696784021723303697793074299122248385435050333161958630059180280752395971655062103) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e48fe05a03016094
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-7492884125395354518076525280801570004852485287756458564093474691762887217976247616359359346162094079408237667259434892230409151111101994082619222531653030161833 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-7492884125395354518076525280801570004852485287756458564093474691762887217976247616359359346162094079408237667259434892230409151111101994082619222531653030161833 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G011082P03AtanDown * q11EdgeS004G011082P03AtanH0) - (((-q11EdgeS004G011082P03AtanDown) * q11EdgeS004G011082P03AtanP6) / (13 : Rat))) = q11EdgeS004G011082P03AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-7492884125254735159187216249485660186697880641234744530531245718692510439907863696784021723303697793074299122248385435050333161958630059180280752395971655062103 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-7492884125254735159187216249485660186697880641234744530531245718692510439907863696784021723303697793074299122248385435050333161958630059180280752395971655062103 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G011082P03AtanDown * q11EdgeS004G011082P03AtanH0) + (((-q11EdgeS004G011082P03AtanDown) * q11EdgeS004G011082P03AtanP6) / (13 : Rat))) + (q11EdgeS004G011082P03AtanUp - q11EdgeS004G011082P03AtanDown)) = q11EdgeS004G011082P03AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_93a2405cd4410d62 : q11EdgeS004G011082P03AtanShifted.lo = N3.frac (6121901313204616066088431255152227350357050036145011792284736321445939934949052353909346988604988760560200289422876649656229589681556941716924345727813286174928032006868663463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G011082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5a094e504cf76731 : q11EdgeS004G011082P03AtanShifted.hi = N3.frac (1224380262643605314639880187123131197676472196469820853488269358817726774338585776011721006363699282468788045527203943735005533745290166467764590789208992707283250035257907781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G011082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082P03AtanShifted_exact : atanS q11EdgeS004G011082P03AtanReduced = q11EdgeS004G011082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G011082P03AtanReduced q11EdgeS004G011082P03AtanRatio q11EdgeS004G011082P03AtanIndex q11EdgeS004G011082P03AtanSeries q11EdgeS004G011082P03AtanShifted
    q11EdgeS004G011082P03AtanIndex_exact q11EdgeS004G011082P03AtanRatio_exact q11EdgeS004G011082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G011082P03AtanSeries.lo = N3.frac (-7492884125395354518076525280801570004852485287756458564093474691762887217976247616359359346162094079408237667259434892230409151111101994082619222531653030161833) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_de354afc859c4c70
  have hBridge9 : q11EdgeS004G011082P03AtanSeries.hi = N3.frac (-7492884125254735159187216249485660186697880641234744530531245718692510439907863696784021723303697793074299122248385435050333161958630059180280752395971655062103) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e48fe05a03016094
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-7492884125395354518076525280801570004852485287756458564093474691762887217976247616359359346162094079408237667259434892230409151111101994082619222531653030161833 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (6121901313204616066088431255152227350357050036145011792284736321445939934949052353909346988604988760560200289422876649656229589681556941716924345727813286174928032006868663463 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G011082P03AtanSeries.lo) = N3.frac (6121901313204616066088431255152227350357050036145011792284736321445939934949052353909346988604988760560200289422876649656229589681556941716924345727813286174928032006868663463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-7492884125254735159187216249485660186697880641234744530531245718692510439907863696784021723303697793074299122248385435050333161958630059180280752395971655062103 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (1224380262643605314639880187123131197676472196469820853488269358817726774338585776011721006363699282468788045527203943735005533745290166467764590789208992707283250035257907781 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G011082P03AtanSeries.hi) = N3.frac (1224380262643605314639880187123131197676472196469820853488269358817726774338585776011721006363699282468788045527203943735005533745290166467764590789208992707283250035257907781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G011082P03AtanShifted.lo = N3.frac (6121901313204616066088431255152227350357050036145011792284736321445939934949052353909346988604988760560200289422876649656229589681556941716924345727813286174928032006868663463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_93a2405cd4410d62
  have hBridge21 : q11EdgeS004G011082P03AtanShifted.hi = N3.frac (1224380262643605314639880187123131197676472196469820853488269358817726774338585776011721006363699282468788045527203943735005533745290166467764590789208992707283250035257907781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5a094e504cf76731
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (6121901313204616066088431255152227350357050036145011792284736321445939934949052353909346988604988760560200289422876649656229589681556941716924345727813286174928032006868663463 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (6121901313204616066088431255152227350357050036145011792284736321445939934949052353909346988604988760560200289422876649656229589681556941716924345727813286174928032006868663463 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G011082P03AtanSeries.lo) = q11EdgeS004G011082P03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (1224380262643605314639880187123131197676472196469820853488269358817726774338585776011721006363699282468788045527203943735005533745290166467764590789208992707283250035257907781 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (1224380262643605314639880187123131197676472196469820853488269358817726774338585776011721006363699282468788045527203943735005533745290166467764590789208992707283250035257907781 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G011082P03AtanSeries.hi) = q11EdgeS004G011082P03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G011082P03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_969ee991dbf13c8b : q11EdgeS004G011082P03AtanPositive.lo = N3.frac (3407894333048494071354713538449948493709414366316564458089287106516796656498354554510000183176278187828547319672366675147040309346656252613656163606513996121413733911171294651) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G011082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d52d058606bbf2ea : q11EdgeS004G011082P03AtanPositive.hi = N3.frac (17039471665255880863958262312679511961839754842733714367508845325708682145956786728537204132524422873588834987229386621133430471121438125389484521911356361733600479487909069657) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G011082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082P03AtanPositive_exact : atanP q11EdgeS004G011082P03AtanMagnitude = q11EdgeS004G011082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G011082P03AtanMagnitude q11EdgeS004G011082P03AtanReduced q11EdgeS004G011082P03AtanShifted q11EdgeS004G011082P03AtanPositive
    q11EdgeS004G011082P03AtanReduced_exact q11EdgeS004G011082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G011082P03AtanMagnitude = N3.frac (707721220897478024357) (311970544337500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (311970544337500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 311970544337499999999 rfl
  have hInt7 : (1 : Int) * 311970544337500000000 < (707721220897478024357 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 395750676559978024356 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G011082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G011082P03AtanShifted.lo = N3.frac (6121901313204616066088431255152227350357050036145011792284736321445939934949052353909346988604988760560200289422876649656229589681556941716924345727813286174928032006868663463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_93a2405cd4410d62
  have hBridge24 : q11EdgeS004G011082P03AtanShifted.hi = N3.frac (1224380262643605314639880187123131197676472196469820853488269358817726774338585776011721006363699282468788045527203943735005533745290166467764590789208992707283250035257907781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5a094e504cf76731
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) - (1224380262643605314639880187123131197676472196469820853488269358817726774338585776011721006363699282468788045527203943735005533745290166467764590789208992707283250035257907781 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (3407894333048494071354713538449948493709414366316564458089287106516796656498354554510000183176278187828547319672366675147040309346656252613656163606513996121413733911171294651 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G011082P03AtanShifted.hi) = N3.frac (3407894333048494071354713538449948493709414366316564458089287106516796656498354554510000183176278187828547319672366675147040309346656252613656163606513996121413733911171294651) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (6121901313204616066088431255152227350357050036145011792284736321445939934949052353909346988604988760560200289422876649656229589681556941716924345727813286174928032006868663463 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (17039471665255880863958262312679511961839754842733714367508845325708682145956786728537204132524422873588834987229386621133430471121438125389484521911356361733600479487909069657 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G011082P03AtanShifted.lo) = N3.frac (17039471665255880863958262312679511961839754842733714367508845325708682145956786728537204132524422873588834987229386621133430471121438125389484521911356361733600479487909069657) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G011082P03AtanPositive.lo = N3.frac (3407894333048494071354713538449948493709414366316564458089287106516796656498354554510000183176278187828547319672366675147040309346656252613656163606513996121413733911171294651) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_969ee991dbf13c8b
  have hBridge46 : q11EdgeS004G011082P03AtanPositive.hi = N3.frac (17039471665255880863958262312679511961839754842733714367508845325708682145956786728537204132524422873588834987229386621133430471121438125389484521911356361733600479487909069657) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d52d058606bbf2ea
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (3407894333048494071354713538449948493709414366316564458089287106516796656498354554510000183176278187828547319672366675147040309346656252613656163606513996121413733911171294651 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (3407894333048494071354713538449948493709414366316564458089287106516796656498354554510000183176278187828547319672366675147040309346656252613656163606513996121413733911171294651 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G011082P03AtanShifted.hi) = q11EdgeS004G011082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (17039471665255880863958262312679511961839754842733714367508845325708682145956786728537204132524422873588834987229386621133430471121438125389484521911356361733600479487909069657 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (17039471665255880863958262312679511961839754842733714367508845325708682145956786728537204132524422873588834987229386621133430471121438125389484521911356361733600479487909069657 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G011082P03AtanShifted.lo) = q11EdgeS004G011082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G011082P03AtanValue_exact : atanI q11EdgeS004G011082P03AtanArgument = q11EdgeS004G011082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G011082P03AtanArgument q11EdgeS004G011082P03AtanMagnitude q11EdgeS004G011082P03AtanPositive q11EdgeS004G011082P03AtanValue
    q11EdgeS004G011082P03AtanMagnitude_exact q11EdgeS004G011082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G011082P03AtanArgument = N3.frac (707721220897478024357) (311970544337500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (311970544337500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 311970544337499999999 rfl
  have hInt7 : (0 : Int) * 311970544337500000000 ≤ (707721220897478024357 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 707721220897478024357 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G011082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G011082P03AtanPositive.lo = N3.frac (3407894333048494071354713538449948493709414366316564458089287106516796656498354554510000183176278187828547319672366675147040309346656252613656163606513996121413733911171294651) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_969ee991dbf13c8b
  have hBridge10 : q11EdgeS004G011082P03AtanPositive.hi = N3.frac (17039471665255880863958262312679511961839754842733714367508845325708682145956786728537204132524422873588834987229386621133430471121438125389484521911356361733600479487909069657) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d52d058606bbf2ea
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1270607832006 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (3407894333048494071354713538449948493709414366316564458089287106516796656498354554510000183176278187828547319672366675147040309346656252613656163606513996121413733911171294651 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2561319776728779710468835994935868798474497531566282802874080264519159472809435920077954163461660102115896045620041318194577683265193389741129272768203272634081172486331826176 rfl
  have hInt13 : (3407894333048494071354713538449948493709414366316564458089287106516796656498354554510000183176278187828547319672366675147040309346656252613656163606513996121413733911171294651 : Int) * 1099511627776 < ((1270607832006 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 387677821924854500226046602936115277757475287713914265971416928998647464371535386416383862714746953061337768110477549777626143156994760860614397737065565765918827513668173823 rfl
  have hBridge14 : (rdn q11EdgeS004G011082P03AtanPositive.lo) = N3.frac (1270607832006) 1099511627776 := root129_rdn_cert (1270607832006 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1270607832008 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (17039471665255880863958262312679511961839754842733714367508845325708682145956786728537204132524422873588834987229386621133430471121438125389484521911356361733600479487909069657 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 12806619474321052681076087244024035192111130366822252649843976073241433052189352824801297257206029710707817277605878252619845831426432407141626919127987131005000089241839992831 rfl
  have hInt17 : (17039471665255880863958262312679511961839754842733714367508845325708682145956786728537204132524422873588834987229386621133430471121438125389484521911356361733600479487909069657 : Int) * 1099511627776 ≤ (1270607832008 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1938368518947118372398325745335885189048733729578732694383509894347601633715503707670392873676005565178351791046716087241173300684508345867091433398357060994999910758160007168 rfl
  have hBridge18 : (rup q11EdgeS004G011082P03AtanPositive.hi) = N3.frac (1270607832008) 1099511627776 := root129_rup_cert (1270607832008 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G011082P03AtanValue.lo = N3.frac (635303916003) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G011082P03AtanValue.hi = N3.frac (158825979001) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1270607832006 : Int) * 549755813888 = (635303916003 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G011082P03AtanPositive.lo) = q11EdgeS004G011082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1270607832008 : Int) * 137438953472 = (158825979001 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G011082P03AtanPositive.hi) = q11EdgeS004G011082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G011082P03 : EV := ⟨⟨((22263153863 : Rat) / 549755813888), ((22263154105 : Rat) / 549755813888)⟩, ⟨((1136864040391 : Rat) / 2199023255552), ((568432020509 : Rat) / 1099511627776)⟩, ⟨((635303916003 : Rat) / 549755813888), ((158825979001 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS004G011082P03AtU_exact : edge q11EdgeS004G011082P03U q11EdgeS004G011082Y = q11EdgeS004G011082P03 := by
  refine q11Edge082_exact q11EdgeS004G011082P03U q11EdgeS004G011082Y q11EdgeS004G011082P03LogArgument q11EdgeS004G011082P03AtanArgument q11EdgeS004G011082P03LogValue q11EdgeS004G011082P03AtanValue q11EdgeS004G011082P03
    q11EdgeS004G011082P03LogArgument_exact q11EdgeS004G011082P03AtanArgument_exact q11EdgeS004G011082P03LogValue_exact q11EdgeS004G011082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G011082P03U = N3.frac (2123163662692434073071) (1383625306124311051250) := rfl
  have hBridge5 : q11EdgeS004G011082Y = N3.frac (748729306410000000) (1106900244899448841) := rfl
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
  have hInt17 : 0 < (1383625306124311051250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1383625306124311051249 rfl
  have hInt18 : (0 : Int) * 1383625306124311051250 ≤ (2123163662692434073071 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2123163662692434073071 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G011082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1106900244899448841 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1106900244899448840 rfl
  have hInt22 : (0 : Int) * 1106900244899448841 ≤ (748729306410000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 748729306410000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G011082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G011082P03LogValue.lo = N3.frac (1136864040391) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G011082P03LogValue.hi = N3.frac (568432020509) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1136864040391 : Int) * (2199023255552 : Int) = (1136864040391 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082P03LogValue.lo) = N3.frac (1136864040391) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (568432020509 : Int) * (1099511627776 : Int) = (568432020509 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082P03LogValue.hi) = N3.frac (568432020509) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G011082P03AtanValue.lo = N3.frac (635303916003) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G011082P03AtanValue.hi = N3.frac (158825979001) (137438953472) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1136864040391 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1062159215161 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082P03LogValue.lo) - (1 : Rat)) = N3.frac (-1062159215161) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1383625306124311051250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (3042624225137615091532866519040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2123163662692434073071 : Int) * (-1062159215161 : Int) * (3042624225137615091532866519040000 : Int) = (-2255137849623749911185827885029431 : Int) * 1383625306124311051250 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G011082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082P03LogValue.lo) - (1 : Rat))) = N3.frac (-2255137849623749911185827885029431) (3042624225137615091532866519040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1106900244899448841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4754100351777523580520103936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (748729306410000000 : Int) * (635303916003 : Int) * (4754100351777523580520103936 : Int) = (3716177034285024136556484375 : Int) * 1106900244899448841 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G011082Y * q11EdgeS004G011082P03AtanValue.lo) = N3.frac (3716177034285024136556484375) (4754100351777523580520103936) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (3042624225137615091532866519040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4754100351777523580520103936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (3042624225137615091532866519040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2255137849623749911185827885029431 : Int) * 4754100351777523580520103936 + (3716177034285024136556484375 : Int) * 3042624225137615091532866519040000) * (3042624225137615091532866519040000 : Int) = (123215452318665536210322114970569 : Int) * 3042624225137615091532866519040000 * 4754100351777523580520103936 := rfl
  have hBridge57 : ((q11EdgeS004G011082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G011082Y * q11EdgeS004G011082P03AtanValue.lo)) = N3.frac (123215452318665536210322114970569) (3042624225137615091532866519040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((568432020509 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-531079607267 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082P03LogValue.hi) - (1 : Rat)) = N3.frac (-531079607267) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1383625306124311051250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1521312112568807545766433259520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2123163662692434073071 : Int) * (-531079607267 : Int) * (1521312112568807545766433259520000 : Int) = (-1127568924146263147338835860606957 : Int) * 1383625306124311051250 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G011082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082P03LogValue.hi) - (1 : Rat))) = N3.frac (-1127568924146263147338835860606957) (1521312112568807545766433259520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1106900244899448841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1188525087944380895130025984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (748729306410000000 : Int) * (158825979001 : Int) * (1188525087944380895130025984 : Int) = (929044258572718396065703125 : Int) * 1106900244899448841 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS004G011082Y * q11EdgeS004G011082P03AtanValue.hi) = N3.frac (929044258572718396065703125) (1188525087944380895130025984) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1521312112568807545766433259520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1188525087944380895130025984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1521312112568807545766433259520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1127568924146263147338835860606957 : Int) * 1188525087944380895130025984 + (929044258572718396065703125 : Int) * 1521312112568807545766433259520000) * (1521312112568807545766433259520000 : Int) = (61607726826816399625264139393043 : Int) * 1521312112568807545766433259520000 * 1188525087944380895130025984 := rfl
  have hBridge77 : ((q11EdgeS004G011082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G011082Y * q11EdgeS004G011082P03AtanValue.hi)) = N3.frac (61607726826816399625264139393043) (1521312112568807545766433259520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (3042624225137615091532866519040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (44526307726 : Int) * 3042624225137615091532866519040000 ≤ (123215452318665536210322114970569 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2992302923389067254923861419884544 rfl
  have hInt80 : (123215452318665536210322114970569 : Int) * 1099511627776 < ((44526307726 : Int)+1) * 3042624225137615091532866519040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50321301748547836609005099155455 rfl
  have hBridge81 : (rdn ((q11EdgeS004G011082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G011082Y * q11EdgeS004G011082P03AtanValue.lo))) = N3.frac (44526307726) 1099511627776 := root129_rdn_cert (44526307726 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1521312112568807545766433259520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((44526308210 : Int)-1) * 1521312112568807545766433259520000 < (61607726826816399625264139393043 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 608415297464809877988470180282367 rfl
  have hInt84 : (61607726826816399625264139393043 : Int) * 1099511627776 ≤ (44526308210 : Int) * 1521312112568807545766433259520000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 912896815103997667777963079237632 rfl
  have hBridge85 : (rup ((q11EdgeS004G011082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G011082Y * q11EdgeS004G011082P03AtanValue.hi))) = N3.frac (44526308210) 1099511627776 := root129_rup_cert (44526308210 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G011082P03.g.lo = N3.frac (22263153863) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (44526307726 : Int) * 549755813888 = (22263153863 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G011082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G011082Y * q11EdgeS004G011082P03AtanValue.lo))) = q11EdgeS004G011082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G011082P03.g.hi = N3.frac (22263154105) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (44526308210 : Int) * 549755813888 = (22263154105 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G011082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G011082Y * q11EdgeS004G011082P03AtanValue.hi))) = q11EdgeS004G011082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G011082P03.l.lo = N3.frac (1136864040391) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1136864040391 : Int) * 2199023255552 = (1136864040391 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082P03LogValue.lo) = q11EdgeS004G011082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G011082P03.l.hi = N3.frac (568432020509) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (568432020509 : Int) * 1099511627776 = (568432020509 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082P03LogValue.hi) = q11EdgeS004G011082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G011082P03.a.lo = N3.frac (635303916003) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (635303916003 : Int) * 549755813888 = (635303916003 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G011082P03AtanValue.lo = q11EdgeS004G011082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G011082P03.a.hi = N3.frac (158825979001) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (158825979001 : Int) * 137438953472 = (158825979001 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS004G011082P03AtanValue.hi = q11EdgeS004G011082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G011082P03_exact : edge (q11EdgeS004G011082X - pinnedEdge 3) q11EdgeS004G011082Y = q11EdgeS004G011082P03 := by
  rw [q11EdgeS004G011082P03U_exact]
  exact q11EdgeS004G011082P03AtU_exact

end Li2Lean.P0.Q11Data
end
