/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G023.Coordinates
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
def q11EdgeS001G023082E0U : Rat := ((751888484710907638369 : Rat) / 313242445333504405000)
def q11EdgeS001G023082E0LogArgument : Rat := ((566552998932561805166371205483388880980161 : Rat) / 98120829558513495592165638154404025000000)
def q11EdgeS001G023082E0AtanArgument : Rat := ((751888484710907638369 : Rat) / 34881305762500000000)
theorem q11EdgeS001G023082E0U_exact : q11EdgeS001G023082X = q11EdgeS001G023082E0U := by
  have hBridge1 : q11EdgeS001G023082X = N3.frac (751888484710907638369) (313242445333504405000) := rfl
  have hBridge2 : q11EdgeS001G023082E0U = N3.frac (751888484710907638369) (313242445333504405000) := rfl
  have hInt3 : (313242445333504405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (313242445333504405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (751888484710907638369 : Int) * 313242445333504405000 = (751888484710907638369 : Int) * 313242445333504405000 := rfl
  have hBridge6 : q11EdgeS001G023082X = q11EdgeS001G023082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS001G023082E0LogArgument_exact : q11EdgeS001G023082E0U ^ 2 + q11EdgeS001G023082Y ^ 2 = q11EdgeS001G023082E0LogArgument := by
  have hBridge1 : q11EdgeS001G023082E0U = N3.frac (751888484710907638369) (313242445333504405000) := rfl
  have hInt2 : (313242445333504405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (313242445333504405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (98120829558513495592165638154404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (751888484710907638369 : Int) * (751888484710907638369 : Int) * (98120829558513495592165638154404025000000 : Int) = (565336293440864789459964955483388880980161 : Int) * 313242445333504405000 * 313242445333504405000 := rfl
  have hBridge6 : (q11EdgeS001G023082E0U * q11EdgeS001G023082E0U) = N3.frac (565336293440864789459964955483388880980161) (98120829558513495592165638154404025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082E0U ^ 2) = (q11EdgeS001G023082E0U * q11EdgeS001G023082E0U) := pow_two q11EdgeS001G023082E0U
  have hBridge8 : (q11EdgeS001G023082E0U ^ 2) = N3.frac (565336293440864789459964955483388880980161) (98120829558513495592165638154404025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082Y = N3.frac (6976261152500000) (62648489066700881) := rfl
  have hInt10 : (62648489066700881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62648489066700881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3924833182340539823686625526176161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6976261152500000 : Int) * (6976261152500000 : Int) * (3924833182340539823686625526176161 : Int) = (48668219667880628256250000000000 : Int) * 62648489066700881 * 62648489066700881 := rfl
  have hBridge14 : (q11EdgeS001G023082Y * q11EdgeS001G023082Y) = N3.frac (48668219667880628256250000000000) (3924833182340539823686625526176161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G023082Y ^ 2) = (q11EdgeS001G023082Y * q11EdgeS001G023082Y) := pow_two q11EdgeS001G023082Y
  have hBridge16 : (q11EdgeS001G023082Y ^ 2) = N3.frac (48668219667880628256250000000000) (3924833182340539823686625526176161) := hBridge15.trans hBridge14
  have hInt17 : (98120829558513495592165638154404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3924833182340539823686625526176161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (98120829558513495592165638154404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((565336293440864789459964955483388880980161 : Int) * 3924833182340539823686625526176161 + (48668219667880628256250000000000 : Int) * 98120829558513495592165638154404025000000) * (98120829558513495592165638154404025000000 : Int) = (566552998932561805166371205483388880980161 : Int) * 98120829558513495592165638154404025000000 * 3924833182340539823686625526176161 := rfl
  have hBridge21 : ((q11EdgeS001G023082E0U ^ 2) + (q11EdgeS001G023082Y ^ 2)) = N3.frac (566552998932561805166371205483388880980161) (98120829558513495592165638154404025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G023082E0LogArgument = N3.frac (566552998932561805166371205483388880980161) (98120829558513495592165638154404025000000) := rfl
  have hInt23 : (98120829558513495592165638154404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (98120829558513495592165638154404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (566552998932561805166371205483388880980161 : Int) * 98120829558513495592165638154404025000000 = (566552998932561805166371205483388880980161 : Int) * 98120829558513495592165638154404025000000 := rfl
  have hBridge26 : ((q11EdgeS001G023082E0U ^ 2) + (q11EdgeS001G023082Y ^ 2)) = q11EdgeS001G023082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G023082E0AtanArgument_exact : q11EdgeS001G023082E0U / q11EdgeS001G023082Y = q11EdgeS001G023082E0AtanArgument := by
  have hBridge1 : q11EdgeS001G023082E0U = N3.frac (751888484710907638369) (313242445333504405000) := rfl
  have hBridge2 : q11EdgeS001G023082Y = N3.frac (6976261152500000) (62648489066700881) := rfl
  have hInt3 : (313242445333504405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62648489066700881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34881305762500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6976261152500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (751888484710907638369 : Int) * 62648489066700881 * (34881305762500000000 : Int) = (751888484710907638369 : Int) * 313242445333504405000 * (6976261152500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G023082E0U / q11EdgeS001G023082Y) = N3.frac (751888484710907638369) (34881305762500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G023082E0AtanArgument = N3.frac (751888484710907638369) (34881305762500000000) := rfl
  have hInt10 : (34881305762500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34881305762500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (751888484710907638369 : Int) * 34881305762500000000 = (751888484710907638369 : Int) * 34881305762500000000 := rfl
  have hBridge13 : (q11EdgeS001G023082E0U / q11EdgeS001G023082Y) = q11EdgeS001G023082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G023082E0LogK : Int := 3
def q11EdgeS001G023082E0LogDown : Rat := ((793577180401 : Rat) / 1099511627776)
def q11EdgeS001G023082E0LogUp : Rat := ((396788590201 : Rat) / 549755813888)
def q11EdgeS001G023082E0LogY : Rat := ((-305934447375 : Rat) / 1893088808177)
theorem q11EdgeS001G023082E0LogK_exact : logRed q11EdgeS001G023082E0LogArgument = q11EdgeS001G023082E0LogK := by
  have hBridge1 : q11EdgeS001G023082E0LogArgument = N3.frac (566552998932561805166371205483388880980161) (98120829558513495592165638154404025000000) := rfl
  have hInt2 : (98120829558513495592165638154404025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-12095463348247336940714883410925236690559 : Int) * 566552998932561805166371205483388880980161 + (69839615749904090194252052675759602549591 : Int) * 98120829558513495592165638154404025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G023082E0LogArgument.num = (566552998932561805166371205483388880980161 : Int) ∧ q11EdgeS001G023082E0LogArgument.den = (98120829558513495592165638154404025000000 : Nat) := N3.canonical hInt2 (-12095463348247336940714883410925236690559) (69839615749904090194252052675759602549591) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 566552998932561805166371205483388880980161 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (566552998932561805166371205483388880980161 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 566552998932561805166371205483388880980161 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 98120829558513495592165638154404025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (98120829558513495592165638154404025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 98120829558513495592165638154404025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (98120829558513495592165638154404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (392483318234053982368662552617616100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (566552998932561805166371205483388880980161 : Int) * 1 * (392483318234053982368662552617616100000000 : Int) = (566552998932561805166371205483388880980161 : Int) * 98120829558513495592165638154404025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G023082E0LogArgument / pow2z (2 : Int)) = N3.frac (566552998932561805166371205483388880980161) (392483318234053982368662552617616100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (392483318234053982368662552617616100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 392483318234053982368662552617616099999999 rfl
  have hInt41 : (4 : Int) * 392483318234053982368662552617616100000000 < (566552998932561805166371205483388880980161 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 129725723861469486024463405979702242940482 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G023082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (138 : Int) - 136 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G023082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G023082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 566552998932561805166371205483388880980161 : Int) - (Nat.log2 98120829558513495592165638154404025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G023082E0LogArgument (2) he hBridge42
theorem q11EdgeS001G023082E0LogDown_exact : rdn (q11EdgeS001G023082E0LogArgument / pow2z q11EdgeS001G023082E0LogK) = q11EdgeS001G023082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G023082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G023082E0LogK]
  have hBridge8 : pow2z q11EdgeS001G023082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082E0LogArgument = N3.frac (566552998932561805166371205483388880980161) (98120829558513495592165638154404025000000) := rfl
  have hInt10 : (98120829558513495592165638154404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (784966636468107964737325105235232200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (566552998932561805166371205483388880980161 : Int) * 1 * (784966636468107964737325105235232200000000 : Int) = (566552998932561805166371205483388880980161 : Int) * 98120829558513495592165638154404025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G023082E0LogArgument / pow2z q11EdgeS001G023082E0LogK) = N3.frac (566552998932561805166371205483388880980161) (784966636468107964737325105235232200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (784966636468107964737325105235232200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (793577180401 : Int) * 784966636468107964737325105235232200000000 ≤ (566552998932561805166371205483388880980161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 497521032704579020650112334791835272551936 rfl
  have hInt18 : (566552998932561805166371205483388880980161 : Int) * 1099511627776 < ((793577180401 : Int)+1) * 784966636468107964737325105235232200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 287445603763528944087212770443396927448063 rfl
  have hBridge19 : (rdn (q11EdgeS001G023082E0LogArgument / pow2z q11EdgeS001G023082E0LogK)) = N3.frac (793577180401) 1099511627776 := root129_rdn_cert (793577180401 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G023082E0LogDown = N3.frac (793577180401) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (793577180401 : Int) * 1099511627776 = (793577180401 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G023082E0LogArgument / pow2z q11EdgeS001G023082E0LogK)) = q11EdgeS001G023082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G023082E0LogUp_exact : rup (q11EdgeS001G023082E0LogArgument / pow2z q11EdgeS001G023082E0LogK) = q11EdgeS001G023082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G023082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G023082E0LogK]
  have hBridge8 : pow2z q11EdgeS001G023082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082E0LogArgument = N3.frac (566552998932561805166371205483388880980161) (98120829558513495592165638154404025000000) := rfl
  have hInt10 : (98120829558513495592165638154404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (784966636468107964737325105235232200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (566552998932561805166371205483388880980161 : Int) * 1 * (784966636468107964737325105235232200000000 : Int) = (566552998932561805166371205483388880980161 : Int) * 98120829558513495592165638154404025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G023082E0LogArgument / pow2z q11EdgeS001G023082E0LogK) = N3.frac (566552998932561805166371205483388880980161) (784966636468107964737325105235232200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (784966636468107964737325105235232200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((793577180402 : Int)-1) * 784966636468107964737325105235232200000000 < (566552998932561805166371205483388880980161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 497521032704579020650112334791835272551935 rfl
  have hInt18 : (566552998932561805166371205483388880980161 : Int) * 1099511627776 ≤ (793577180402 : Int) * 784966636468107964737325105235232200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 287445603763528944087212770443396927448064 rfl
  have hBridge19 : (rup (q11EdgeS001G023082E0LogArgument / pow2z q11EdgeS001G023082E0LogK)) = N3.frac (793577180402) 1099511627776 := root129_rup_cert (793577180402 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G023082E0LogUp = N3.frac (396788590201) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (793577180402 : Int) * 549755813888 = (396788590201 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G023082E0LogArgument / pow2z q11EdgeS001G023082E0LogK)) = q11EdgeS001G023082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G023082E0LogY_exact : logCoordinate q11EdgeS001G023082E0LogDown = q11EdgeS001G023082E0LogY := by
  have hBridge1 : q11EdgeS001G023082E0LogDown = N3.frac (793577180401) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((793577180401 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-305934447375 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G023082E0LogDown - (1 : Rat)) = N3.frac (-305934447375) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((793577180401 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1893088808177 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G023082E0LogDown + (1 : Rat)) = N3.frac (1893088808177) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1893088808177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1893088808177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-305934447375 : Int) * 1099511627776 * (1893088808177 : Int) = (-305934447375 : Int) * 1099511627776 * (1893088808177 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G023082E0LogDown - (1 : Rat)) / (q11EdgeS001G023082E0LogDown + (1 : Rat))) = N3.frac (-305934447375) (1893088808177) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G023082E0LogDown = ((q11EdgeS001G023082E0LogDown - (1 : Rat)) / (q11EdgeS001G023082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G023082E0LogDown = N3.frac (-305934447375) (1893088808177) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G023082E0LogY = N3.frac (-305934447375) (1893088808177) := rfl
  have hInt23 : (1893088808177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1893088808177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-305934447375 : Int) * 1893088808177 = (-305934447375 : Int) * 1893088808177 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G023082E0LogDown = q11EdgeS001G023082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G023082E0LogH0 : Rat := ((6560346812558053708247825755025710279322415723331603134410766904556008924737619474363991981199509229366563122635385992789764 : Rat) / 6502832459287297224707639248168148375590423093328170278205211428373313106341802432026649931698685574536443955997705827524139)
def q11EdgeS001G023082E0LogH1 : Rat := ((1843489783783480480671855551106734301045436603589349671209478731077507743339209555291372384259462891 : Rat) / 5443545328505358129616530769919558859826486546908656492194908379748345532628956744366792967549088673)
def q11EdgeS001G023082E0LogH2 : Rat := ((515953487058764636090843225541160638742977255552182348804944484909656966304 : Rat) / 2531562287067694873826538642830072328798980138858549605741081627348318815895)
def q11EdgeS001G023082E0LogH3 : Rat := ((20601396167964955561392895897887241025554269624593 : Rat) / 141278682767499097585741025061769607680133992184651)
def q11EdgeS001G023082E0LogH4 : Rat := ((40264000566910977122212244 : Rat) / 354794738328856415904269571)
def q11EdgeS001G023082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G023082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G023082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G023082E0LogP1 : Rat := ((93595886090646644390625 : Rat) / 3583785235645014302063329)
def q11EdgeS001G023082E0LogP2 : Rat := ((8760189893093301997551768076780426777587890625 : Rat) / 12843516615227190689612820460160873425466726562241)
def q11EdgeS001G023082E0LogP3 : Rat := ((819917735366394699160003345958915156926602983186399660190582275390625 : Rat) / 46028405219412634069573429869637678705436002524700901922565120497242160289)
def q11EdgeS001G023082E0LogP4 : Rat := ((76740926963054037880908124163731035410697371052905327266326322867285593900740146636962890625 : Rat) / 164955919045616913018682750603622995752317774148747166430148738780252894928150204374751302046942081)
def q11EdgeS001G023082E0LogP5 : Rat := ((7182635058524639457968043485198591999968855201649741072484045087840974416364586426938860623353160917758941650390625 : Rat) / 591166587207936111337058113469831670508220281211651843473201038943028464212891130184240902881698688594222177817973257047649)
def q11EdgeS001G023082E0LogP6 : Rat := ((672265092768357248836797767594659593637679999732241005889060775694493364799526014624105999315626868711925773174749338068068027496337890625 : Rat) / 2118614087042452214284152003906095570490789616212150446409381411824418139665711800222378378778418171658362807510109751740387577410805328871568563521)
theorem q11EdgeS001G023082E0LogH6_exact : hsum (q11EdgeS001G023082E0LogY ^ 2) 6 0 = q11EdgeS001G023082E0LogH6 := by
  have hBridge1 : q11EdgeS001G023082E0LogY = N3.frac (-305934447375) (1893088808177) := rfl
  have hInt2 : (1893088808177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1893088808177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3583785235645014302063329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-305934447375 : Int) * (-305934447375 : Int) * (3583785235645014302063329 : Int) = (93595886090646644390625 : Int) * 1893088808177 * 1893088808177 := rfl
  have hBridge6 : (q11EdgeS001G023082E0LogY * q11EdgeS001G023082E0LogY) = N3.frac (93595886090646644390625) (3583785235645014302063329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082E0LogY ^ 2) = (q11EdgeS001G023082E0LogY * q11EdgeS001G023082E0LogY) := pow_two q11EdgeS001G023082E0LogY
  have hBridge8 : (q11EdgeS001G023082E0LogY ^ 2) = N3.frac (93595886090646644390625) (3583785235645014302063329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G023082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G023082E0LogH5_exact : hsum (q11EdgeS001G023082E0LogY ^ 2) 5 1 = q11EdgeS001G023082E0LogH5 := by
  have hBridge1 : q11EdgeS001G023082E0LogY = N3.frac (-305934447375) (1893088808177) := rfl
  have hInt2 : (1893088808177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1893088808177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3583785235645014302063329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-305934447375 : Int) * (-305934447375 : Int) * (3583785235645014302063329 : Int) = (93595886090646644390625 : Int) * 1893088808177 * 1893088808177 := rfl
  have hBridge6 : (q11EdgeS001G023082E0LogY * q11EdgeS001G023082E0LogY) = N3.frac (93595886090646644390625) (3583785235645014302063329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082E0LogY ^ 2) = (q11EdgeS001G023082E0LogY * q11EdgeS001G023082E0LogY) := pow_two q11EdgeS001G023082E0LogY
  have hBridge8 : (q11EdgeS001G023082E0LogY ^ 2) = N3.frac (93595886090646644390625) (3583785235645014302063329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G023082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3583785235645014302063329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (93595886090646644390625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3583785235645014302063329 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G023082E0LogY ^ 2) * q11EdgeS001G023082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G023082E0LogY ^ 2) * q11EdgeS001G023082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G023082E0LogY ^ 2) * q11EdgeS001G023082E0LogH6)) = q11EdgeS001G023082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G023082E0LogY ^ 2) 5 0 q11EdgeS001G023082E0LogH6 q11EdgeS001G023082E0LogH5 q11EdgeS001G023082E0LogH6_exact hBridge32
theorem q11EdgeS001G023082E0LogH4_exact : hsum (q11EdgeS001G023082E0LogY ^ 2) 4 2 = q11EdgeS001G023082E0LogH4 := by
  have hBridge1 : q11EdgeS001G023082E0LogY = N3.frac (-305934447375) (1893088808177) := rfl
  have hInt2 : (1893088808177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1893088808177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3583785235645014302063329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-305934447375 : Int) * (-305934447375 : Int) * (3583785235645014302063329 : Int) = (93595886090646644390625 : Int) * 1893088808177 * 1893088808177 := rfl
  have hBridge6 : (q11EdgeS001G023082E0LogY * q11EdgeS001G023082E0LogY) = N3.frac (93595886090646644390625) (3583785235645014302063329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082E0LogY ^ 2) = (q11EdgeS001G023082E0LogY * q11EdgeS001G023082E0LogY) := pow_two q11EdgeS001G023082E0LogY
  have hBridge8 : (q11EdgeS001G023082E0LogY ^ 2) = N3.frac (93595886090646644390625) (3583785235645014302063329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082E0LogH4 = N3.frac (40264000566910977122212244) (354794738328856415904269571) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G023082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3583785235645014302063329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39421637592095157322696619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (93595886090646644390625 : Int) * (1 : Int) * (39421637592095157322696619 : Int) = (93595886090646644390625 : Int) * 3583785235645014302063329 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G023082E0LogY ^ 2) * q11EdgeS001G023082E0LogH5) = N3.frac (93595886090646644390625) (39421637592095157322696619) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39421637592095157322696619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (354794738328856415904269571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39421637592095157322696619 + (93595886090646644390625 : Int) * 9) * (354794738328856415904269571 : Int) = (40264000566910977122212244 : Int) * 9 * 39421637592095157322696619 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G023082E0LogY ^ 2) * q11EdgeS001G023082E0LogH5)) = N3.frac (40264000566910977122212244) (354794738328856415904269571) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (354794738328856415904269571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (354794738328856415904269571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (40264000566910977122212244 : Int) * 354794738328856415904269571 = (40264000566910977122212244 : Int) * 354794738328856415904269571 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G023082E0LogY ^ 2) * q11EdgeS001G023082E0LogH5)) = q11EdgeS001G023082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G023082E0LogY ^ 2) 4 1 q11EdgeS001G023082E0LogH5 q11EdgeS001G023082E0LogH4 q11EdgeS001G023082E0LogH5_exact hBridge32
theorem q11EdgeS001G023082E0LogH3_exact : hsum (q11EdgeS001G023082E0LogY ^ 2) 3 3 = q11EdgeS001G023082E0LogH3 := by
  have hBridge1 : q11EdgeS001G023082E0LogY = N3.frac (-305934447375) (1893088808177) := rfl
  have hInt2 : (1893088808177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1893088808177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3583785235645014302063329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-305934447375 : Int) * (-305934447375 : Int) * (3583785235645014302063329 : Int) = (93595886090646644390625 : Int) * 1893088808177 * 1893088808177 := rfl
  have hBridge6 : (q11EdgeS001G023082E0LogY * q11EdgeS001G023082E0LogY) = N3.frac (93595886090646644390625) (3583785235645014302063329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082E0LogY ^ 2) = (q11EdgeS001G023082E0LogY * q11EdgeS001G023082E0LogY) := pow_two q11EdgeS001G023082E0LogY
  have hBridge8 : (q11EdgeS001G023082E0LogY ^ 2) = N3.frac (93595886090646644390625) (3583785235645014302063329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082E0LogH3 = N3.frac (20601396167964955561392895897887241025554269624593) (141278682767499097585741025061769607680133992184651) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G023082E0LogH4 = N3.frac (40264000566910977122212244) (354794738328856415904269571) := rfl
  have hInt19 : (3583785235645014302063329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (354794738328856415904269571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (141278682767499097585741025061769607680133992184651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (93595886090646644390625 : Int) * (40264000566910977122212244 : Int) * (141278682767499097585741025061769607680133992184651 : Int) = (418727201179370192001320889063011356963699312500 : Int) * 3583785235645014302063329 * 354794738328856415904269571 := rfl
  have hBridge23 : ((q11EdgeS001G023082E0LogY ^ 2) * q11EdgeS001G023082E0LogH4) = N3.frac (418727201179370192001320889063011356963699312500) (141278682767499097585741025061769607680133992184651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (141278682767499097585741025061769607680133992184651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (141278682767499097585741025061769607680133992184651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 141278682767499097585741025061769607680133992184651 + (418727201179370192001320889063011356963699312500 : Int) * 7) * (141278682767499097585741025061769607680133992184651 : Int) = (20601396167964955561392895897887241025554269624593 : Int) * 7 * 141278682767499097585741025061769607680133992184651 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G023082E0LogY ^ 2) * q11EdgeS001G023082E0LogH4)) = N3.frac (20601396167964955561392895897887241025554269624593) (141278682767499097585741025061769607680133992184651) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (141278682767499097585741025061769607680133992184651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (141278682767499097585741025061769607680133992184651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (20601396167964955561392895897887241025554269624593 : Int) * 141278682767499097585741025061769607680133992184651 = (20601396167964955561392895897887241025554269624593 : Int) * 141278682767499097585741025061769607680133992184651 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G023082E0LogY ^ 2) * q11EdgeS001G023082E0LogH4)) = q11EdgeS001G023082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G023082E0LogY ^ 2) 3 2 q11EdgeS001G023082E0LogH4 q11EdgeS001G023082E0LogH3 q11EdgeS001G023082E0LogH4_exact hBridge32
theorem q11EdgeS001G023082E0LogH2_exact : hsum (q11EdgeS001G023082E0LogY ^ 2) 2 4 = q11EdgeS001G023082E0LogH2 := by
  have hBridge1 : q11EdgeS001G023082E0LogY = N3.frac (-305934447375) (1893088808177) := rfl
  have hInt2 : (1893088808177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1893088808177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3583785235645014302063329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-305934447375 : Int) * (-305934447375 : Int) * (3583785235645014302063329 : Int) = (93595886090646644390625 : Int) * 1893088808177 * 1893088808177 := rfl
  have hBridge6 : (q11EdgeS001G023082E0LogY * q11EdgeS001G023082E0LogY) = N3.frac (93595886090646644390625) (3583785235645014302063329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082E0LogY ^ 2) = (q11EdgeS001G023082E0LogY * q11EdgeS001G023082E0LogY) := pow_two q11EdgeS001G023082E0LogY
  have hBridge8 : (q11EdgeS001G023082E0LogY ^ 2) = N3.frac (93595886090646644390625) (3583785235645014302063329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082E0LogH2 = N3.frac (515953487058764636090843225541160638742977255552182348804944484909656966304) (2531562287067694873826538642830072328798980138858549605741081627348318815895) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G023082E0LogH3 = N3.frac (20601396167964955561392895897887241025554269624593) (141278682767499097585741025061769607680133992184651) := rfl
  have hInt19 : (3583785235645014302063329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (141278682767499097585741025061769607680133992184651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (506312457413538974765307728566014465759796027771709921148216325469663763179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (93595886090646644390625 : Int) * (20601396167964955561392895897887241025554269624593 : Int) * (506312457413538974765307728566014465759796027771709921148216325469663763179 : Int) = (1928205929045132265107099395029234596636245556094485531345631887998640625 : Int) * 3583785235645014302063329 * 141278682767499097585741025061769607680133992184651 := rfl
  have hBridge23 : ((q11EdgeS001G023082E0LogY ^ 2) * q11EdgeS001G023082E0LogH3) = N3.frac (1928205929045132265107099395029234596636245556094485531345631887998640625) (506312457413538974765307728566014465759796027771709921148216325469663763179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (506312457413538974765307728566014465759796027771709921148216325469663763179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2531562287067694873826538642830072328798980138858549605741081627348318815895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 506312457413538974765307728566014465759796027771709921148216325469663763179 + (1928205929045132265107099395029234596636245556094485531345631887998640625 : Int) * 5) * (2531562287067694873826538642830072328798980138858549605741081627348318815895 : Int) = (515953487058764636090843225541160638742977255552182348804944484909656966304 : Int) * 5 * 506312457413538974765307728566014465759796027771709921148216325469663763179 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G023082E0LogY ^ 2) * q11EdgeS001G023082E0LogH3)) = N3.frac (515953487058764636090843225541160638742977255552182348804944484909656966304) (2531562287067694873826538642830072328798980138858549605741081627348318815895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2531562287067694873826538642830072328798980138858549605741081627348318815895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2531562287067694873826538642830072328798980138858549605741081627348318815895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (515953487058764636090843225541160638742977255552182348804944484909656966304 : Int) * 2531562287067694873826538642830072328798980138858549605741081627348318815895 = (515953487058764636090843225541160638742977255552182348804944484909656966304 : Int) * 2531562287067694873826538642830072328798980138858549605741081627348318815895 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G023082E0LogY ^ 2) * q11EdgeS001G023082E0LogH3)) = q11EdgeS001G023082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G023082E0LogY ^ 2) 2 3 q11EdgeS001G023082E0LogH3 q11EdgeS001G023082E0LogH2 q11EdgeS001G023082E0LogH3_exact hBridge32
theorem q11EdgeS001G023082E0LogH1_exact : hsum (q11EdgeS001G023082E0LogY ^ 2) 1 5 = q11EdgeS001G023082E0LogH1 := by
  have hBridge1 : q11EdgeS001G023082E0LogY = N3.frac (-305934447375) (1893088808177) := rfl
  have hInt2 : (1893088808177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1893088808177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3583785235645014302063329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-305934447375 : Int) * (-305934447375 : Int) * (3583785235645014302063329 : Int) = (93595886090646644390625 : Int) * 1893088808177 * 1893088808177 := rfl
  have hBridge6 : (q11EdgeS001G023082E0LogY * q11EdgeS001G023082E0LogY) = N3.frac (93595886090646644390625) (3583785235645014302063329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082E0LogY ^ 2) = (q11EdgeS001G023082E0LogY * q11EdgeS001G023082E0LogY) := pow_two q11EdgeS001G023082E0LogY
  have hBridge8 : (q11EdgeS001G023082E0LogY ^ 2) = N3.frac (93595886090646644390625) (3583785235645014302063329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082E0LogH1 = N3.frac (1843489783783480480671855551106734301045436603589349671209478731077507743339209555291372384259462891) (5443545328505358129616530769919558859826486546908656492194908379748345532628956744366792967549088673) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G023082E0LogH2 = N3.frac (515953487058764636090843225541160638742977255552182348804944484909656966304) (2531562287067694873826538642830072328798980138858549605741081627348318815895) := rfl
  have hInt19 : (3583785235645014302063329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2531562287067694873826538642830072328798980138858549605741081627348318815895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1814515109501786043205510256639852953275495515636218830731636126582781844209652248122264322516362891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (93595886090646644390625 : Int) * (515953487058764636090843225541160638742977255552182348804944484909656966304 : Int) * (1814515109501786043205510256639852953275495515636218830731636126582781844209652248122264322516362891 : Int) = (9658224760564812488781764822293782589980362651043613492614201498241966376519102389702687247700000 : Int) * 3583785235645014302063329 * 2531562287067694873826538642830072328798980138858549605741081627348318815895 := rfl
  have hBridge23 : ((q11EdgeS001G023082E0LogY ^ 2) * q11EdgeS001G023082E0LogH2) = N3.frac (9658224760564812488781764822293782589980362651043613492614201498241966376519102389702687247700000) (1814515109501786043205510256639852953275495515636218830731636126582781844209652248122264322516362891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1814515109501786043205510256639852953275495515636218830731636126582781844209652248122264322516362891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5443545328505358129616530769919558859826486546908656492194908379748345532628956744366792967549088673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1814515109501786043205510256639852953275495515636218830731636126582781844209652248122264322516362891 + (9658224760564812488781764822293782589980362651043613492614201498241966376519102389702687247700000 : Int) * 3) * (5443545328505358129616530769919558859826486546908656492194908379748345532628956744366792967549088673 : Int) = (1843489783783480480671855551106734301045436603589349671209478731077507743339209555291372384259462891 : Int) * 3 * 1814515109501786043205510256639852953275495515636218830731636126582781844209652248122264322516362891 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G023082E0LogY ^ 2) * q11EdgeS001G023082E0LogH2)) = N3.frac (1843489783783480480671855551106734301045436603589349671209478731077507743339209555291372384259462891) (5443545328505358129616530769919558859826486546908656492194908379748345532628956744366792967549088673) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5443545328505358129616530769919558859826486546908656492194908379748345532628956744366792967549088673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5443545328505358129616530769919558859826486546908656492194908379748345532628956744366792967549088673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1843489783783480480671855551106734301045436603589349671209478731077507743339209555291372384259462891 : Int) * 5443545328505358129616530769919558859826486546908656492194908379748345532628956744366792967549088673 = (1843489783783480480671855551106734301045436603589349671209478731077507743339209555291372384259462891 : Int) * 5443545328505358129616530769919558859826486546908656492194908379748345532628956744366792967549088673 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G023082E0LogY ^ 2) * q11EdgeS001G023082E0LogH2)) = q11EdgeS001G023082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G023082E0LogY ^ 2) 1 4 q11EdgeS001G023082E0LogH2 q11EdgeS001G023082E0LogH1 q11EdgeS001G023082E0LogH2_exact hBridge32
theorem q11EdgeS001G023082E0LogH0_exact : hsum (q11EdgeS001G023082E0LogY ^ 2) 0 6 = q11EdgeS001G023082E0LogH0 := by
  have hBridge1 : q11EdgeS001G023082E0LogY = N3.frac (-305934447375) (1893088808177) := rfl
  have hInt2 : (1893088808177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1893088808177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3583785235645014302063329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-305934447375 : Int) * (-305934447375 : Int) * (3583785235645014302063329 : Int) = (93595886090646644390625 : Int) * 1893088808177 * 1893088808177 := rfl
  have hBridge6 : (q11EdgeS001G023082E0LogY * q11EdgeS001G023082E0LogY) = N3.frac (93595886090646644390625) (3583785235645014302063329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082E0LogY ^ 2) = (q11EdgeS001G023082E0LogY * q11EdgeS001G023082E0LogY) := pow_two q11EdgeS001G023082E0LogY
  have hBridge8 : (q11EdgeS001G023082E0LogY ^ 2) = N3.frac (93595886090646644390625) (3583785235645014302063329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082E0LogH0 = N3.frac (6560346812558053708247825755025710279322415723331603134410766904556008924737619474363991981199509229366563122635385992789764) (6502832459287297224707639248168148375590423093328170278205211428373313106341802432026649931698685574536443955997705827524139) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G023082E0LogH1 = N3.frac (1843489783783480480671855551106734301045436603589349671209478731077507743339209555291372384259462891) (5443545328505358129616530769919558859826486546908656492194908379748345532628956744366792967549088673) := rfl
  have hInt19 : (3583785235645014302063329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5443545328505358129616530769919558859826486546908656492194908379748345532628956744366792967549088673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6502832459287297224707639248168148375590423093328170278205211428373313106341802432026649931698685574536443955997705827524139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (93595886090646644390625 : Int) * (1843489783783480480671855551106734301045436603589349671209478731077507743339209555291372384259462891 : Int) * (6502832459287297224707639248168148375590423093328170278205211428373313106341802432026649931698685574536443955997705827524139 : Int) = (57514353270756483540186506857561903731992630003432856205555476182695818395817042337342049500823654830119166637680165265625 : Int) * 3583785235645014302063329 * 5443545328505358129616530769919558859826486546908656492194908379748345532628956744366792967549088673 := rfl
  have hBridge23 : ((q11EdgeS001G023082E0LogY ^ 2) * q11EdgeS001G023082E0LogH1) = N3.frac (57514353270756483540186506857561903731992630003432856205555476182695818395817042337342049500823654830119166637680165265625) (6502832459287297224707639248168148375590423093328170278205211428373313106341802432026649931698685574536443955997705827524139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6502832459287297224707639248168148375590423093328170278205211428373313106341802432026649931698685574536443955997705827524139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6502832459287297224707639248168148375590423093328170278205211428373313106341802432026649931698685574536443955997705827524139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6502832459287297224707639248168148375590423093328170278205211428373313106341802432026649931698685574536443955997705827524139 + (57514353270756483540186506857561903731992630003432856205555476182695818395817042337342049500823654830119166637680165265625 : Int) * 1) * (6502832459287297224707639248168148375590423093328170278205211428373313106341802432026649931698685574536443955997705827524139 : Int) = (6560346812558053708247825755025710279322415723331603134410766904556008924737619474363991981199509229366563122635385992789764 : Int) * 1 * 6502832459287297224707639248168148375590423093328170278205211428373313106341802432026649931698685574536443955997705827524139 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G023082E0LogY ^ 2) * q11EdgeS001G023082E0LogH1)) = N3.frac (6560346812558053708247825755025710279322415723331603134410766904556008924737619474363991981199509229366563122635385992789764) (6502832459287297224707639248168148375590423093328170278205211428373313106341802432026649931698685574536443955997705827524139) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6502832459287297224707639248168148375590423093328170278205211428373313106341802432026649931698685574536443955997705827524139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6502832459287297224707639248168148375590423093328170278205211428373313106341802432026649931698685574536443955997705827524139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6560346812558053708247825755025710279322415723331603134410766904556008924737619474363991981199509229366563122635385992789764 : Int) * 6502832459287297224707639248168148375590423093328170278205211428373313106341802432026649931698685574536443955997705827524139 = (6560346812558053708247825755025710279322415723331603134410766904556008924737619474363991981199509229366563122635385992789764 : Int) * 6502832459287297224707639248168148375590423093328170278205211428373313106341802432026649931698685574536443955997705827524139 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G023082E0LogY ^ 2) * q11EdgeS001G023082E0LogH1)) = q11EdgeS001G023082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G023082E0LogY ^ 2) 0 5 q11EdgeS001G023082E0LogH1 q11EdgeS001G023082E0LogH0 q11EdgeS001G023082E0LogH1_exact hBridge32
theorem q11EdgeS001G023082E0LogP0_exact : (q11EdgeS001G023082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G023082E0LogP0 := by
  have hBridge1 : q11EdgeS001G023082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G023082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G023082E0LogP1_exact : (q11EdgeS001G023082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G023082E0LogP1 := by
  have hBridge1 : q11EdgeS001G023082E0LogP1 = N3.frac (93595886090646644390625) (3583785235645014302063329) := rfl
  have hBridge2 : q11EdgeS001G023082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G023082E0LogY = N3.frac (-305934447375) (1893088808177) := rfl
  have hInt4 : (1893088808177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1893088808177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3583785235645014302063329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-305934447375 : Int) * (-305934447375 : Int) * (3583785235645014302063329 : Int) = (93595886090646644390625 : Int) * 1893088808177 * 1893088808177 := rfl
  have hBridge8 : (q11EdgeS001G023082E0LogY * q11EdgeS001G023082E0LogY) = N3.frac (93595886090646644390625) (3583785235645014302063329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082E0LogY ^ 2) = (q11EdgeS001G023082E0LogY * q11EdgeS001G023082E0LogY) := pow_two q11EdgeS001G023082E0LogY
  have hBridge10 : (q11EdgeS001G023082E0LogY ^ 2) = N3.frac (93595886090646644390625) (3583785235645014302063329) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3583785235645014302063329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3583785235645014302063329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (93595886090646644390625 : Int) * (3583785235645014302063329 : Int) = (93595886090646644390625 : Int) * 1 * 3583785235645014302063329 := rfl
  have hBridge15 : (q11EdgeS001G023082E0LogP0 * (q11EdgeS001G023082E0LogY ^ 2)) = N3.frac (93595886090646644390625) (3583785235645014302063329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3583785235645014302063329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3583785235645014302063329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (93595886090646644390625 : Int) * 3583785235645014302063329 = (93595886090646644390625 : Int) * 3583785235645014302063329 := rfl
  have hBridge19 : (q11EdgeS001G023082E0LogP0 * (q11EdgeS001G023082E0LogY ^ 2)) = q11EdgeS001G023082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082E0LogY ^ 2) 0 q11EdgeS001G023082E0LogP0 q11EdgeS001G023082E0LogP1 q11EdgeS001G023082E0LogP0_exact hBridge19
theorem q11EdgeS001G023082E0LogP2_exact : (q11EdgeS001G023082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G023082E0LogP2 := by
  have hBridge1 : q11EdgeS001G023082E0LogP2 = N3.frac (8760189893093301997551768076780426777587890625) (12843516615227190689612820460160873425466726562241) := rfl
  have hBridge2 : q11EdgeS001G023082E0LogP1 = N3.frac (93595886090646644390625) (3583785235645014302063329) := rfl
  have hBridge3 : q11EdgeS001G023082E0LogY = N3.frac (-305934447375) (1893088808177) := rfl
  have hInt4 : (1893088808177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1893088808177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3583785235645014302063329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-305934447375 : Int) * (-305934447375 : Int) * (3583785235645014302063329 : Int) = (93595886090646644390625 : Int) * 1893088808177 * 1893088808177 := rfl
  have hBridge8 : (q11EdgeS001G023082E0LogY * q11EdgeS001G023082E0LogY) = N3.frac (93595886090646644390625) (3583785235645014302063329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082E0LogY ^ 2) = (q11EdgeS001G023082E0LogY * q11EdgeS001G023082E0LogY) := pow_two q11EdgeS001G023082E0LogY
  have hBridge10 : (q11EdgeS001G023082E0LogY ^ 2) = N3.frac (93595886090646644390625) (3583785235645014302063329) := hBridge9.trans hBridge8
  have hInt11 : (3583785235645014302063329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3583785235645014302063329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12843516615227190689612820460160873425466726562241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (93595886090646644390625 : Int) * (93595886090646644390625 : Int) * (12843516615227190689612820460160873425466726562241 : Int) = (8760189893093301997551768076780426777587890625 : Int) * 3583785235645014302063329 * 3583785235645014302063329 := rfl
  have hBridge15 : (q11EdgeS001G023082E0LogP1 * (q11EdgeS001G023082E0LogY ^ 2)) = N3.frac (8760189893093301997551768076780426777587890625) (12843516615227190689612820460160873425466726562241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12843516615227190689612820460160873425466726562241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12843516615227190689612820460160873425466726562241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8760189893093301997551768076780426777587890625 : Int) * 12843516615227190689612820460160873425466726562241 = (8760189893093301997551768076780426777587890625 : Int) * 12843516615227190689612820460160873425466726562241 := rfl
  have hBridge19 : (q11EdgeS001G023082E0LogP1 * (q11EdgeS001G023082E0LogY ^ 2)) = q11EdgeS001G023082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082E0LogY ^ 2) 1 q11EdgeS001G023082E0LogP1 q11EdgeS001G023082E0LogP2 q11EdgeS001G023082E0LogP1_exact hBridge19
theorem q11EdgeS001G023082E0LogP3_exact : (q11EdgeS001G023082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G023082E0LogP3 := by
  have hBridge1 : q11EdgeS001G023082E0LogP3 = N3.frac (819917735366394699160003345958915156926602983186399660190582275390625) (46028405219412634069573429869637678705436002524700901922565120497242160289) := rfl
  have hBridge2 : q11EdgeS001G023082E0LogP2 = N3.frac (8760189893093301997551768076780426777587890625) (12843516615227190689612820460160873425466726562241) := rfl
  have hBridge3 : q11EdgeS001G023082E0LogY = N3.frac (-305934447375) (1893088808177) := rfl
  have hInt4 : (1893088808177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1893088808177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3583785235645014302063329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-305934447375 : Int) * (-305934447375 : Int) * (3583785235645014302063329 : Int) = (93595886090646644390625 : Int) * 1893088808177 * 1893088808177 := rfl
  have hBridge8 : (q11EdgeS001G023082E0LogY * q11EdgeS001G023082E0LogY) = N3.frac (93595886090646644390625) (3583785235645014302063329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082E0LogY ^ 2) = (q11EdgeS001G023082E0LogY * q11EdgeS001G023082E0LogY) := pow_two q11EdgeS001G023082E0LogY
  have hBridge10 : (q11EdgeS001G023082E0LogY ^ 2) = N3.frac (93595886090646644390625) (3583785235645014302063329) := hBridge9.trans hBridge8
  have hInt11 : (12843516615227190689612820460160873425466726562241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3583785235645014302063329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (46028405219412634069573429869637678705436002524700901922565120497242160289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8760189893093301997551768076780426777587890625 : Int) * (93595886090646644390625 : Int) * (46028405219412634069573429869637678705436002524700901922565120497242160289 : Int) = (819917735366394699160003345958915156926602983186399660190582275390625 : Int) * 12843516615227190689612820460160873425466726562241 * 3583785235645014302063329 := rfl
  have hBridge15 : (q11EdgeS001G023082E0LogP2 * (q11EdgeS001G023082E0LogY ^ 2)) = N3.frac (819917735366394699160003345958915156926602983186399660190582275390625) (46028405219412634069573429869637678705436002524700901922565120497242160289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (46028405219412634069573429869637678705436002524700901922565120497242160289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (46028405219412634069573429869637678705436002524700901922565120497242160289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (819917735366394699160003345958915156926602983186399660190582275390625 : Int) * 46028405219412634069573429869637678705436002524700901922565120497242160289 = (819917735366394699160003345958915156926602983186399660190582275390625 : Int) * 46028405219412634069573429869637678705436002524700901922565120497242160289 := rfl
  have hBridge19 : (q11EdgeS001G023082E0LogP2 * (q11EdgeS001G023082E0LogY ^ 2)) = q11EdgeS001G023082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082E0LogY ^ 2) 2 q11EdgeS001G023082E0LogP2 q11EdgeS001G023082E0LogP3 q11EdgeS001G023082E0LogP2_exact hBridge19
theorem q11EdgeS001G023082E0LogP4_exact : (q11EdgeS001G023082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G023082E0LogP4 := by
  have hBridge1 : q11EdgeS001G023082E0LogP4 = N3.frac (76740926963054037880908124163731035410697371052905327266326322867285593900740146636962890625) (164955919045616913018682750603622995752317774148747166430148738780252894928150204374751302046942081) := rfl
  have hBridge2 : q11EdgeS001G023082E0LogP3 = N3.frac (819917735366394699160003345958915156926602983186399660190582275390625) (46028405219412634069573429869637678705436002524700901922565120497242160289) := rfl
  have hBridge3 : q11EdgeS001G023082E0LogY = N3.frac (-305934447375) (1893088808177) := rfl
  have hInt4 : (1893088808177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1893088808177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3583785235645014302063329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-305934447375 : Int) * (-305934447375 : Int) * (3583785235645014302063329 : Int) = (93595886090646644390625 : Int) * 1893088808177 * 1893088808177 := rfl
  have hBridge8 : (q11EdgeS001G023082E0LogY * q11EdgeS001G023082E0LogY) = N3.frac (93595886090646644390625) (3583785235645014302063329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082E0LogY ^ 2) = (q11EdgeS001G023082E0LogY * q11EdgeS001G023082E0LogY) := pow_two q11EdgeS001G023082E0LogY
  have hBridge10 : (q11EdgeS001G023082E0LogY ^ 2) = N3.frac (93595886090646644390625) (3583785235645014302063329) := hBridge9.trans hBridge8
  have hInt11 : (46028405219412634069573429869637678705436002524700901922565120497242160289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3583785235645014302063329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (164955919045616913018682750603622995752317774148747166430148738780252894928150204374751302046942081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (819917735366394699160003345958915156926602983186399660190582275390625 : Int) * (93595886090646644390625 : Int) * (164955919045616913018682750603622995752317774148747166430148738780252894928150204374751302046942081 : Int) = (76740926963054037880908124163731035410697371052905327266326322867285593900740146636962890625 : Int) * 46028405219412634069573429869637678705436002524700901922565120497242160289 * 3583785235645014302063329 := rfl
  have hBridge15 : (q11EdgeS001G023082E0LogP3 * (q11EdgeS001G023082E0LogY ^ 2)) = N3.frac (76740926963054037880908124163731035410697371052905327266326322867285593900740146636962890625) (164955919045616913018682750603622995752317774148747166430148738780252894928150204374751302046942081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (164955919045616913018682750603622995752317774148747166430148738780252894928150204374751302046942081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (164955919045616913018682750603622995752317774148747166430148738780252894928150204374751302046942081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (76740926963054037880908124163731035410697371052905327266326322867285593900740146636962890625 : Int) * 164955919045616913018682750603622995752317774148747166430148738780252894928150204374751302046942081 = (76740926963054037880908124163731035410697371052905327266326322867285593900740146636962890625 : Int) * 164955919045616913018682750603622995752317774148747166430148738780252894928150204374751302046942081 := rfl
  have hBridge19 : (q11EdgeS001G023082E0LogP3 * (q11EdgeS001G023082E0LogY ^ 2)) = q11EdgeS001G023082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082E0LogY ^ 2) 3 q11EdgeS001G023082E0LogP3 q11EdgeS001G023082E0LogP4 q11EdgeS001G023082E0LogP3_exact hBridge19
theorem q11EdgeS001G023082E0LogP5_exact : (q11EdgeS001G023082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G023082E0LogP5 := by
  have hBridge1 : q11EdgeS001G023082E0LogP5 = N3.frac (7182635058524639457968043485198591999968855201649741072484045087840974416364586426938860623353160917758941650390625) (591166587207936111337058113469831670508220281211651843473201038943028464212891130184240902881698688594222177817973257047649) := rfl
  have hBridge2 : q11EdgeS001G023082E0LogP4 = N3.frac (76740926963054037880908124163731035410697371052905327266326322867285593900740146636962890625) (164955919045616913018682750603622995752317774148747166430148738780252894928150204374751302046942081) := rfl
  have hBridge3 : q11EdgeS001G023082E0LogY = N3.frac (-305934447375) (1893088808177) := rfl
  have hInt4 : (1893088808177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1893088808177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3583785235645014302063329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-305934447375 : Int) * (-305934447375 : Int) * (3583785235645014302063329 : Int) = (93595886090646644390625 : Int) * 1893088808177 * 1893088808177 := rfl
  have hBridge8 : (q11EdgeS001G023082E0LogY * q11EdgeS001G023082E0LogY) = N3.frac (93595886090646644390625) (3583785235645014302063329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082E0LogY ^ 2) = (q11EdgeS001G023082E0LogY * q11EdgeS001G023082E0LogY) := pow_two q11EdgeS001G023082E0LogY
  have hBridge10 : (q11EdgeS001G023082E0LogY ^ 2) = N3.frac (93595886090646644390625) (3583785235645014302063329) := hBridge9.trans hBridge8
  have hInt11 : (164955919045616913018682750603622995752317774148747166430148738780252894928150204374751302046942081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3583785235645014302063329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (591166587207936111337058113469831670508220281211651843473201038943028464212891130184240902881698688594222177817973257047649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (76740926963054037880908124163731035410697371052905327266326322867285593900740146636962890625 : Int) * (93595886090646644390625 : Int) * (591166587207936111337058113469831670508220281211651843473201038943028464212891130184240902881698688594222177817973257047649 : Int) = (7182635058524639457968043485198591999968855201649741072484045087840974416364586426938860623353160917758941650390625 : Int) * 164955919045616913018682750603622995752317774148747166430148738780252894928150204374751302046942081 * 3583785235645014302063329 := rfl
  have hBridge15 : (q11EdgeS001G023082E0LogP4 * (q11EdgeS001G023082E0LogY ^ 2)) = N3.frac (7182635058524639457968043485198591999968855201649741072484045087840974416364586426938860623353160917758941650390625) (591166587207936111337058113469831670508220281211651843473201038943028464212891130184240902881698688594222177817973257047649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (591166587207936111337058113469831670508220281211651843473201038943028464212891130184240902881698688594222177817973257047649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (591166587207936111337058113469831670508220281211651843473201038943028464212891130184240902881698688594222177817973257047649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7182635058524639457968043485198591999968855201649741072484045087840974416364586426938860623353160917758941650390625 : Int) * 591166587207936111337058113469831670508220281211651843473201038943028464212891130184240902881698688594222177817973257047649 = (7182635058524639457968043485198591999968855201649741072484045087840974416364586426938860623353160917758941650390625 : Int) * 591166587207936111337058113469831670508220281211651843473201038943028464212891130184240902881698688594222177817973257047649 := rfl
  have hBridge19 : (q11EdgeS001G023082E0LogP4 * (q11EdgeS001G023082E0LogY ^ 2)) = q11EdgeS001G023082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082E0LogY ^ 2) 4 q11EdgeS001G023082E0LogP4 q11EdgeS001G023082E0LogP5 q11EdgeS001G023082E0LogP4_exact hBridge19
theorem q11EdgeS001G023082E0LogP6_exact : (q11EdgeS001G023082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G023082E0LogP6 := by
  have hBridge1 : q11EdgeS001G023082E0LogP6 = N3.frac (672265092768357248836797767594659593637679999732241005889060775694493364799526014624105999315626868711925773174749338068068027496337890625) (2118614087042452214284152003906095570490789616212150446409381411824418139665711800222378378778418171658362807510109751740387577410805328871568563521) := rfl
  have hBridge2 : q11EdgeS001G023082E0LogP5 = N3.frac (7182635058524639457968043485198591999968855201649741072484045087840974416364586426938860623353160917758941650390625) (591166587207936111337058113469831670508220281211651843473201038943028464212891130184240902881698688594222177817973257047649) := rfl
  have hBridge3 : q11EdgeS001G023082E0LogY = N3.frac (-305934447375) (1893088808177) := rfl
  have hInt4 : (1893088808177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1893088808177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3583785235645014302063329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-305934447375 : Int) * (-305934447375 : Int) * (3583785235645014302063329 : Int) = (93595886090646644390625 : Int) * 1893088808177 * 1893088808177 := rfl
  have hBridge8 : (q11EdgeS001G023082E0LogY * q11EdgeS001G023082E0LogY) = N3.frac (93595886090646644390625) (3583785235645014302063329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082E0LogY ^ 2) = (q11EdgeS001G023082E0LogY * q11EdgeS001G023082E0LogY) := pow_two q11EdgeS001G023082E0LogY
  have hBridge10 : (q11EdgeS001G023082E0LogY ^ 2) = N3.frac (93595886090646644390625) (3583785235645014302063329) := hBridge9.trans hBridge8
  have hInt11 : (591166587207936111337058113469831670508220281211651843473201038943028464212891130184240902881698688594222177817973257047649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3583785235645014302063329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2118614087042452214284152003906095570490789616212150446409381411824418139665711800222378378778418171658362807510109751740387577410805328871568563521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7182635058524639457968043485198591999968855201649741072484045087840974416364586426938860623353160917758941650390625 : Int) * (93595886090646644390625 : Int) * (2118614087042452214284152003906095570490789616212150446409381411824418139665711800222378378778418171658362807510109751740387577410805328871568563521 : Int) = (672265092768357248836797767594659593637679999732241005889060775694493364799526014624105999315626868711925773174749338068068027496337890625 : Int) * 591166587207936111337058113469831670508220281211651843473201038943028464212891130184240902881698688594222177817973257047649 * 3583785235645014302063329 := rfl
  have hBridge15 : (q11EdgeS001G023082E0LogP5 * (q11EdgeS001G023082E0LogY ^ 2)) = N3.frac (672265092768357248836797767594659593637679999732241005889060775694493364799526014624105999315626868711925773174749338068068027496337890625) (2118614087042452214284152003906095570490789616212150446409381411824418139665711800222378378778418171658362807510109751740387577410805328871568563521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2118614087042452214284152003906095570490789616212150446409381411824418139665711800222378378778418171658362807510109751740387577410805328871568563521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2118614087042452214284152003906095570490789616212150446409381411824418139665711800222378378778418171658362807510109751740387577410805328871568563521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (672265092768357248836797767594659593637679999732241005889060775694493364799526014624105999315626868711925773174749338068068027496337890625 : Int) * 2118614087042452214284152003906095570490789616212150446409381411824418139665711800222378378778418171658362807510109751740387577410805328871568563521 = (672265092768357248836797767594659593637679999732241005889060775694493364799526014624105999315626868711925773174749338068068027496337890625 : Int) * 2118614087042452214284152003906095570490789616212150446409381411824418139665711800222378378778418171658362807510109751740387577410805328871568563521 := rfl
  have hBridge19 : (q11EdgeS001G023082E0LogP5 * (q11EdgeS001G023082E0LogY ^ 2)) = q11EdgeS001G023082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082E0LogY ^ 2) 5 q11EdgeS001G023082E0LogP5 q11EdgeS001G023082E0LogP6 q11EdgeS001G023082E0LogP5_exact hBridge19
def q11EdgeS001G023082E0LogPositive : QI := ⟨((963925877597 : Rat) / 549755813888), ((481962938857 : Rat) / 274877906944)⟩
theorem q11EdgeS001G023082E0LogPositive_exact : logPos q11EdgeS001G023082E0LogArgument q11EdgeS001G023082E0LogK = q11EdgeS001G023082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G023082E0LogArgument q11EdgeS001G023082E0LogK q11EdgeS001G023082E0LogDown q11EdgeS001G023082E0LogUp q11EdgeS001G023082E0LogY q11EdgeS001G023082E0LogH0 q11EdgeS001G023082E0LogP6 q11EdgeS001G023082E0LogPositive
    q11EdgeS001G023082E0LogDown_exact q11EdgeS001G023082E0LogUp_exact q11EdgeS001G023082E0LogY_exact q11EdgeS001G023082E0LogH0_exact q11EdgeS001G023082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G023082E0LogDown = N3.frac (793577180401) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G023082E0LogUp = N3.frac (396788590201) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G023082E0LogY = N3.frac (-305934447375) (1893088808177) := rfl
  have hBridge7 : q11EdgeS001G023082E0LogH0 = N3.frac (6560346812558053708247825755025710279322415723331603134410766904556008924737619474363991981199509229366563122635385992789764) (6502832459287297224707639248168148375590423093328170278205211428373313106341802432026649931698685574536443955997705827524139) := rfl
  have hBridge8 : q11EdgeS001G023082E0LogP6 = N3.frac (672265092768357248836797767594659593637679999732241005889060775694493364799526014624105999315626868711925773174749338068068027496337890625) (2118614087042452214284152003906095570490789616212150446409381411824418139665711800222378378778418171658362807510109751740387577410805328871568563521) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (793577180401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 793577180400 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G023082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1893088808177 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1893088808176 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-305934447375 : Int) * 1 < (0 : Int) * 1893088808177 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 305934447374 rfl
  have hBridge16 : q11EdgeS001G023082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G023082E0LogY) = N3.frac (305934447375) (1893088808177) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-305934447375) (1893088808177))
  have hInt18 : (1893088808177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6502832459287297224707639248168148375590423093328170278205211428373313106341802432026649931698685574536443955997705827524139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12310439350126899377957344541581908338839372612443803512307618221569535110317456426439330773901463127376659187911451955973919822208084603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-305934447375 : Int) * (6560346812558053708247825755025710279322415723331603134410766904556008924737619474363991981199509229366563122635385992789764 : Int) * (12310439350126899377957344541581908338839372612443803512307618221569535110317456426439330773901463127376659187911451955973919822208084603 : Int) = (-2007036076688290871338368051909082803221360143767464898798775819195281960125171580762585866367203245707471610226511167323952183896669500 : Int) * 1893088808177 * 6502832459287297224707639248168148375590423093328170278205211428373313106341802432026649931698685574536443955997705827524139 := rfl
  have hBridge22 : (q11EdgeS001G023082E0LogY * q11EdgeS001G023082E0LogH0) = N3.frac (-2007036076688290871338368051909082803221360143767464898798775819195281960125171580762585866367203245707471610226511167323952183896669500) (12310439350126899377957344541581908338839372612443803512307618221569535110317456426439330773901463127376659187911451955973919822208084603) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (12310439350126899377957344541581908338839372612443803512307618221569535110317456426439330773901463127376659187911451955973919822208084603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12310439350126899377957344541581908338839372612443803512307618221569535110317456426439330773901463127376659187911451955973919822208084603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-2007036076688290871338368051909082803221360143767464898798775819195281960125171580762585866367203245707471610226511167323952183896669500 : Int) * (12310439350126899377957344541581908338839372612443803512307618221569535110317456426439330773901463127376659187911451955973919822208084603 : Int) = (-4014072153376581742676736103818165606442720287534929797597551638390563920250343161525171732734406491414943220453022334647904367793339000 : Int) * 1 * 12310439350126899377957344541581908338839372612443803512307618221569535110317456426439330773901463127376659187911451955973919822208084603 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G023082E0LogY * q11EdgeS001G023082E0LogH0)) = N3.frac (-4014072153376581742676736103818165606442720287534929797597551638390563920250343161525171732734406491414943220453022334647904367793339000) (12310439350126899377957344541581908338839372612443803512307618221569535110317456426439330773901463127376659187911451955973919822208084603) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1893088808177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2118614087042452214284152003906095570490789616212150446409381411824418139665711800222378378778418171658362807510109751740387577410805328871568563521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4010724617026198801142659932293696712165867805510707125779354365942505351206261881075347408645969125754049446884377334800675670436677787555238260216509808711217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (305934447375 : Int) * (672265092768357248836797767594659593637679999732241005889060775694493364799526014624105999315626868711925773174749338068068027496337890625 : Int) * (4010724617026198801142659932293696712165867805510707125779354365942505351206261881075347408645969125754049446884377334800675670436677787555238260216509808711217 : Int) = (205669049645590483809461086593705865780785696695173300106983928969883659390547268945962037254048434281084689488236538046001442125998437404632568359375 : Int) * 1893088808177 * 2118614087042452214284152003906095570490789616212150446409381411824418139665711800222378378778418171658362807510109751740387577410805328871568563521 := rfl
  have hBridge32 : ((-q11EdgeS001G023082E0LogY) * q11EdgeS001G023082E0LogP6) = N3.frac (205669049645590483809461086593705865780785696695173300106983928969883659390547268945962037254048434281084689488236538046001442125998437404632568359375) (4010724617026198801142659932293696712165867805510707125779354365942505351206261881075347408645969125754049446884377334800675670436677787555238260216509808711217) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1893088808177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1893088808177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3583785235645014302063329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-305934447375 : Int) * (-305934447375 : Int) * (3583785235645014302063329 : Int) = (93595886090646644390625 : Int) * 1893088808177 * 1893088808177 := rfl
  have hBridge37 : (q11EdgeS001G023082E0LogY * q11EdgeS001G023082E0LogY) = N3.frac (93595886090646644390625) (3583785235645014302063329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G023082E0LogY ^ 2) = (q11EdgeS001G023082E0LogY * q11EdgeS001G023082E0LogY) := pow_two q11EdgeS001G023082E0LogY
  have hBridge39 : (q11EdgeS001G023082E0LogY ^ 2) = N3.frac (93595886090646644390625) (3583785235645014302063329) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3583785235645014302063329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3583785235645014302063329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3583785235645014302063329 - (93595886090646644390625 : Int) * 1) * (3583785235645014302063329 : Int) = (3490189349554367657672704 : Int) * 1 * 3583785235645014302063329 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G023082E0LogY ^ 2)) = N3.frac (3490189349554367657672704) (3583785235645014302063329) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4010724617026198801142659932293696712165867805510707125779354365942505351206261881075347408645969125754049446884377334800675670436677787555238260216509808711217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3583785235645014302063329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3905978573467990494072107540797563668538125492335011731035080112695277716326992770739890150357688422213949149143076375817652215626976818601484148627413865070592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3490189349554367657672704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (205669049645590483809461086593705865780785696695173300106983928969883659390547268945962037254048434281084689488236538046001442125998437404632568359375 : Int) * 3583785235645014302063329 * (3905978573467990494072107540797563668538125492335011731035080112695277716326992770739890150357688422213949149143076375817652215626976818601484148627413865070592 : Int) = (205669049645590483809461086593705865780785696695173300106983928969883659390547268945962037254048434281084689488236538046001442125998437404632568359375 : Int) * 4010724617026198801142659932293696712165867805510707125779354365942505351206261881075347408645969125754049446884377334800675670436677787555238260216509808711217 * (3490189349554367657672704 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G023082E0LogY) * q11EdgeS001G023082E0LogP6) / ((1 : Rat) - (q11EdgeS001G023082E0LogY ^ 2))) = N3.frac (205669049645590483809461086593705865780785696695173300106983928969883659390547268945962037254048434281084689488236538046001442125998437404632568359375) (3905978573467990494072107540797563668538125492335011731035080112695277716326992770739890150357688422213949149143076375817652215626976818601484148627413865070592) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3905978573467990494072107540797563668538125492335011731035080112695277716326992770739890150357688422213949149143076375817652215626976818601484148627413865070592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1952989286733995247036053770398781834269062746167505865517540056347638858163496385369945075178844211106974574571538187908826107813488409300742074313706932535296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (205669049645590483809461086593705865780785696695173300106983928969883659390547268945962037254048434281084689488236538046001442125998437404632568359375 : Int) * (1952989286733995247036053770398781834269062746167505865517540056347638858163496385369945075178844211106974574571538187908826107813488409300742074313706932535296 : Int) = (205669049645590483809461086593705865780785696695173300106983928969883659390547268945962037254048434281084689488236538046001442125998437404632568359375 : Int) * 1 * 3905978573467990494072107540797563668538125492335011731035080112695277716326992770739890150357688422213949149143076375817652215626976818601484148627413865070592 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G023082E0LogY) * q11EdgeS001G023082E0LogP6) / ((1 : Rat) - (q11EdgeS001G023082E0LogY ^ 2)))) = N3.frac (205669049645590483809461086593705865780785696695173300106983928969883659390547268945962037254048434281084689488236538046001442125998437404632568359375) (1952989286733995247036053770398781834269062746167505865517540056347638858163496385369945075178844211106974574571538187908826107813488409300742074313706932535296) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS001G023082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS001G023082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G023082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G023082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((396788590201 : Int) * 1099511627776 - (793577180401 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G023082E0LogUp - q11EdgeS001G023082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (793577180401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (793577180401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (793577180401 : Int) = (1 : Int) * 1099511627776 * (793577180401 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G023082E0LogUp - q11EdgeS001G023082E0LogDown) / q11EdgeS001G023082E0LogDown) = N3.frac (1) (793577180401) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (12310439350126899377957344541581908338839372612443803512307618221569535110317456426439330773901463127376659187911451955973919822208084603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1952989286733995247036053770398781834269062746167505865517540056347638858163496385369945075178844211106974574571538187908826107813488409300742074313706932535296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (21482882154073947717396591474386600176959690207842564520692940619824027439798460239069395826967286322176720320286920066997087185948372502308162817450776257888256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-4014072153376581742676736103818165606442720287534929797597551638390563920250343161525171732734406491414943220453022334647904367793339000 : Int) * 1952989286733995247036053770398781834269062746167505865517540056347638858163496385369945075178844211106974574571538187908826107813488409300742074313706932535296 - (205669049645590483809461086593705865780785696695173300106983928969883659390547268945962037254048434281084689488236538046001442125998437404632568359375 : Int) * 12310439350126899377957344541581908338839372612443803512307618221569535110317456426439330773901463127376659187911451955973919822208084603) * (21482882154073947717396591474386600176959690207842564520692940619824027439798460239069395826967286322176720320286920066997087185948372502308162817450776257888256 : Int) = (-7004935941291215426958898198329891442146316739291222499477531082500714239586512585635992198552716923945596288438709774149903880526990369329460042185344911281125 : Int) * 12310439350126899377957344541581908338839372612443803512307618221569535110317456426439330773901463127376659187911451955973919822208084603 * 1952989286733995247036053770398781834269062746167505865517540056347638858163496385369945075178844211106974574571538187908826107813488409300742074313706932535296 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G023082E0LogY * q11EdgeS001G023082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G023082E0LogY) * q11EdgeS001G023082E0LogP6) / ((1 : Rat) - (q11EdgeS001G023082E0LogY ^ 2))))) = N3.frac (-7004935941291215426958898198329891442146316739291222499477531082500714239586512585635992198552716923945596288438709774149903880526990369329460042185344911281125) (21482882154073947717396591474386600176959690207842564520692940619824027439798460239069395826967286322176720320286920066997087185948372502308162817450776257888256) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G023082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (21482882154073947717396591474386600176959690207842564520692940619824027439798460239069395826967286322176720320286920066997087185948372502308162817450776257888256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (10243836476361249788950248467629718864898533920213014850946874914085401267909269446882913506969111596191749725478611024378341286634622813371735962605846528000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-7004935941291215426958898198329891442146316739291222499477531082500714239586512585635992198552716923945596288438709774149903880526990369329460042185344911281125 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 21482882154073947717396591474386600176959690207842564520692940619824027439798460239069395826967286322176720320286920066997087185948372502308162817450776257888256) * (10243836476361249788950248467629718864898533920213014850946874914085401267909269446882913506969111596191749725478611024378341286634622813371735962605846528000000000000000000000 : Int) = (17961245367480539785947516981634329245412188140643559459820827826882028919541918416085425330545122332983892614246484450299937567869973550073929485169788585245292378055796946903 : Int) * 21482882154073947717396591474386600176959690207842564520692940619824027439798460239069395826967286322176720320286920066997087185948372502308162817450776257888256 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G023082E0LogY * q11EdgeS001G023082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G023082E0LogY) * q11EdgeS001G023082E0LogP6) / ((1 : Rat) - (q11EdgeS001G023082E0LogY ^ 2))))) + ((q11EdgeS001G023082E0LogK : Rat) * L2.lo)) = N3.frac (17961245367480539785947516981634329245412188140643559459820827826882028919541918416085425330545122332983892614246484450299937567869973550073929485169788585245292378055796946903) (10243836476361249788950248467629718864898533920213014850946874914085401267909269446882913506969111596191749725478611024378341286634622813371735962605846528000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (12310439350126899377957344541581908338839372612443803512307618221569535110317456426439330773901463127376659187911451955973919822208084603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1952989286733995247036053770398781834269062746167505865517540056347638858163496385369945075178844211106974574571538187908826107813488409300742074313706932535296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (21482882154073947717396591474386600176959690207842564520692940619824027439798460239069395826967286322176720320286920066997087185948372502308162817450776257888256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-4014072153376581742676736103818165606442720287534929797597551638390563920250343161525171732734406491414943220453022334647904367793339000 : Int) * 1952989286733995247036053770398781834269062746167505865517540056347638858163496385369945075178844211106974574571538187908826107813488409300742074313706932535296 + (205669049645590483809461086593705865780785696695173300106983928969883659390547268945962037254048434281084689488236538046001442125998437404632568359375 : Int) * 12310439350126899377957344541581908338839372612443803512307618221569535110317456426439330773901463127376659187911451955973919822208084603) * (21482882154073947717396591474386600176959690207842564520692940619824027439798460239069395826967286322176720320286920066997087185948372502308162817450776257888256 : Int) = (-7004935936766496334755907554521747537084787692113937172183718480147067802249072079043952281741552104356530734254846605408700043514958642557494419283428407374875 : Int) * 12310439350126899377957344541581908338839372612443803512307618221569535110317456426439330773901463127376659187911451955973919822208084603 * 1952989286733995247036053770398781834269062746167505865517540056347638858163496385369945075178844211106974574571538187908826107813488409300742074313706932535296 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G023082E0LogY * q11EdgeS001G023082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G023082E0LogY) * q11EdgeS001G023082E0LogP6) / ((1 : Rat) - (q11EdgeS001G023082E0LogY ^ 2))))) = N3.frac (-7004935936766496334755907554521747537084787692113937172183718480147067802249072079043952281741552104356530734254846605408700043514958642557494419283428407374875) (21482882154073947717396591474386600176959690207842564520692940619824027439798460239069395826967286322176720320286920066997087185948372502308162817450776257888256) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (21482882154073947717396591474386600176959690207842564520692940619824027439798460239069395826967286322176720320286920066997087185948372502308162817450776257888256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (793577180401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (21482882154073947717396591474386600176959690207842564520692940619824027439798460239069395826967286322176720320286920066997087185948372502308162817450776257888256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-7004935936766496334755907554521747537084787692113937172183718480147067802249072079043952281741552104356530734254846605408700043514958642557494419283428407374875 : Int) * 793577180401 + (1 : Int) * 21482882154073947717396591474386600176959690207842564520692940619824027439798460239069395826967286322176720320286920066997087185948372502308162817450776257888256) * (21482882154073947717396591474386600176959690207842564520692940619824027439798460239069395826967286322176720320286920066997087185948372502308162817450776257888256 : Int) = (-7004935936739425392338916053067304253583169307002597758696305120160783691527385123478518821246467583190689759172026697063961429911229635215255772050565101909019 : Int) * 21482882154073947717396591474386600176959690207842564520692940619824027439798460239069395826967286322176720320286920066997087185948372502308162817450776257888256 * 793577180401 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G023082E0LogY * q11EdgeS001G023082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G023082E0LogY) * q11EdgeS001G023082E0LogP6) / ((1 : Rat) - (q11EdgeS001G023082E0LogY ^ 2))))) + ((q11EdgeS001G023082E0LogUp - q11EdgeS001G023082E0LogDown) / q11EdgeS001G023082E0LogDown)) = N3.frac (-7004935936739425392338916053067304253583169307002597758696305120160783691527385123478518821246467583190689759172026697063961429911229635215255772050565101909019) (21482882154073947717396591474386600176959690207842564520692940619824027439798460239069395826967286322176720320286920066997087185948372502308162817450776257888256) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G023082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (21482882154073947717396591474386600176959690207842564520692940619824027439798460239069395826967286322176720320286920066997087185948372502308162817450776257888256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (10243836476361249788950248467629718864898533920213014850946874914085401267909269446882913506969111596191749725478611024378341286634622813371735962605846528000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-7004935936739425392338916053067304253583169307002597758696305120160783691527385123478518821246467583190689759172026697063961429911229635215255772050565101909019 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 21482882154073947717396591474386600176959690207842564520692940619824027439798460239069395826967286322176720320286920066997087185948372502308162817450776257888256) * (10243836476361249788950248467629718864898533920213014850946874914085401267909269446882913506969111596191749725478611024378341286634622813371735962605846528000000000000000000000 : Int) = (17961245369651002410823744738003352106757163233870843195721756816751842000148954188417113953794960552374816456079401156410163536982666141891401719749172877313311524237071517737 : Int) * 21482882154073947717396591474386600176959690207842564520692940619824027439798460239069395826967286322176720320286920066997087185948372502308162817450776257888256 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G023082E0LogY * q11EdgeS001G023082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G023082E0LogY) * q11EdgeS001G023082E0LogP6) / ((1 : Rat) - (q11EdgeS001G023082E0LogY ^ 2))))) + ((q11EdgeS001G023082E0LogUp - q11EdgeS001G023082E0LogDown) / q11EdgeS001G023082E0LogDown)) + ((q11EdgeS001G023082E0LogK : Rat) * L2.hi)) = N3.frac (17961245369651002410823744738003352106757163233870843195721756816751842000148954188417113953794960552374816456079401156410163536982666141891401719749172877313311524237071517737) (10243836476361249788950248467629718864898533920213014850946874914085401267909269446882913506969111596191749725478611024378341286634622813371735962605846528000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (10243836476361249788950248467629718864898533920213014850946874914085401267909269446882913506969111596191749725478611024378341286634622813371735962605846528000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1927851755194 : Int) * 10243836476361249788950248467629718864898533920213014850946874914085401267909269446882913506969111596191749725478611024378341286634622813371735962605846528000000000000000000000 ≤ (17961245367480539785947516981634329245412188140643559459820827826882028919541918416085425330545122332983892614246484450299937567869973550073929485169788585245292378055796946903 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9311900015086431919801238853664787788956651117920577274187560496363124020375310438078567895046789033028240581773354522975251026996184679263520089844692405175283242248571977728 rfl
  have hInt115 : (17961245367480539785947516981634329245412188140643559459820827826882028919541918416085425330545122332983892614246484450299937567869973550073929485169788585245292378055796946903 : Int) * 1099511627776 < ((1927851755194 : Int)+1) * 10243836476361249788950248467629718864898533920213014850946874914085401267909269446882913506969111596191749725478611024378341286634622813371735962605846528000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 931936461274817869149009613964931075941882802292437576759314417722277247533959008804345611922322563163509143705256501403090259638438134108215872761154122824716757751428022271 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G023082E0LogY * q11EdgeS001G023082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G023082E0LogY) * q11EdgeS001G023082E0LogP6) / ((1 : Rat) - (q11EdgeS001G023082E0LogY ^ 2))))) + ((q11EdgeS001G023082E0LogK : Rat) * L2.lo))) = N3.frac (1927851755194) 1099511627776 := root129_rdn_cert (1927851755194 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (10243836476361249788950248467629718864898533920213014850946874914085401267909269446882913506969111596191749725478611024378341286634622813371735962605846528000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1927851755428 : Int)-1) * 10243836476361249788950248467629718864898533920213014850946874914085401267909269446882913506969111596191749725478611024378341286634622813371735962605846528000000000000000000000 < (17961245369651002410823744738003352106757163233870843195721756816751842000148954188417113953794960552374816456079401156410163536982666141891401719749172877313311524237071517737 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8946894727546082026210023515911005700106341303729040525911300097563628832191830450569740502415867734508365498335746421105461252654304083711978466235588110882180990335725862911 rfl
  have hInt119 : (17961245369651002410823744738003352106757163233870843195721756816751842000148954188417113953794960552374816456079401156410163536982666141891401719749172877313311524237071517737 : Int) * 1099511627776 ≤ (1927851755428 : Int) * 10243836476361249788950248467629718864898533920213014850946874914085401267909269446882913506969111596191749725478611024378341286634622813371735962605846528000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1296941748815167762740224951718713164792192616483974325035574816521772435717438996313173004553243861683384227142864603272880033980318729659757496370258417117819009664274137088 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G023082E0LogY * q11EdgeS001G023082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G023082E0LogY) * q11EdgeS001G023082E0LogP6) / ((1 : Rat) - (q11EdgeS001G023082E0LogY ^ 2))))) + ((q11EdgeS001G023082E0LogUp - q11EdgeS001G023082E0LogDown) / q11EdgeS001G023082E0LogDown)) + ((q11EdgeS001G023082E0LogK : Rat) * L2.hi))) = N3.frac (1927851755428) 1099511627776 := root129_rup_cert (1927851755428 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G023082E0LogPositive.lo = N3.frac (963925877597) (549755813888) := rfl
  have hBridge122 : q11EdgeS001G023082E0LogPositive.hi = N3.frac (481962938857) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1927851755194 : Int) * 549755813888 = (963925877597 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G023082E0LogY * q11EdgeS001G023082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G023082E0LogY) * q11EdgeS001G023082E0LogP6) / ((1 : Rat) - (q11EdgeS001G023082E0LogY ^ 2))))) + ((q11EdgeS001G023082E0LogK : Rat) * L2.lo))) = q11EdgeS001G023082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1927851755428 : Int) * 274877906944 = (481962938857 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G023082E0LogY * q11EdgeS001G023082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G023082E0LogY) * q11EdgeS001G023082E0LogP6) / ((1 : Rat) - (q11EdgeS001G023082E0LogY ^ 2))))) + ((q11EdgeS001G023082E0LogUp - q11EdgeS001G023082E0LogDown) / q11EdgeS001G023082E0LogDown)) + ((q11EdgeS001G023082E0LogK : Rat) * L2.hi))) = q11EdgeS001G023082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G023082E0LogValue : QI := ⟨((963925877597 : Rat) / 549755813888), ((481962938857 : Rat) / 274877906944)⟩
theorem q11EdgeS001G023082E0LogValue_exact : logI q11EdgeS001G023082E0LogArgument = q11EdgeS001G023082E0LogValue := by
  refine q11LogI082_exact q11EdgeS001G023082E0LogArgument q11EdgeS001G023082E0LogK q11EdgeS001G023082E0LogPositive q11EdgeS001G023082E0LogValue q11EdgeS001G023082E0LogK_exact q11EdgeS001G023082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G023082E0LogArgument = N3.frac (566552998932561805166371205483388880980161) (98120829558513495592165638154404025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (98120829558513495592165638154404025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98120829558513495592165638154404024999999 rfl
  have hInt7 : (0 : Int) * 98120829558513495592165638154404025000000 < (566552998932561805166371205483388880980161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 566552998932561805166371205483388880980160 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G023082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G023082E0LogPositive.lo = N3.frac (963925877597) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G023082E0LogPositive.hi = N3.frac (481962938857) (274877906944) := rfl
  have hBridge11 : q11EdgeS001G023082E0LogValue.lo = N3.frac (963925877597) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G023082E0LogValue.hi = N3.frac (481962938857) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (963925877597 : Int) * 549755813888 = (963925877597 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G023082E0LogPositive.lo = q11EdgeS001G023082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (481962938857 : Int) * 274877906944 = (481962938857 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS001G023082E0LogPositive.hi = q11EdgeS001G023082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G023082E0AtanMagnitude : Rat := ((751888484710907638369 : Rat) / 34881305762500000000)
def q11EdgeS001G023082E0AtanReduced : Rat := ((34881305762500000000 : Rat) / 751888484710907638369)
def q11EdgeS001G023082E0AtanRatio : Rat := ((34881305762500000000 : Rat) / 751888484710907638369)
def q11EdgeS001G023082E0AtanDown : Rat := ((51008097687 : Rat) / 1099511627776)
def q11EdgeS001G023082E0AtanUp : Rat := ((6376012211 : Rat) / 137438953472)
def q11EdgeS001G023082E0AtanIndex : Nat := 0
theorem q11EdgeS001G023082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G023082E0AtanArgument = q11EdgeS001G023082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS001G023082E0AtanArgument = N3.frac (751888484710907638369) (34881305762500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (34881305762500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34881305762499999999 rfl
  have hInt5 : (0 : Int) * 34881305762500000000 ≤ (751888484710907638369 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 751888484710907638369 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G023082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G023082E0AtanMagnitude = N3.frac (751888484710907638369) (34881305762500000000) := rfl
  have hInt8 : (34881305762500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34881305762500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (751888484710907638369 : Int) * 34881305762500000000 = (751888484710907638369 : Int) * 34881305762500000000 := rfl
  have hBridge11 : q11EdgeS001G023082E0AtanArgument = q11EdgeS001G023082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G023082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS001G023082E0AtanMagnitude = q11EdgeS001G023082E0AtanReduced := by
  have hBridge1 : q11EdgeS001G023082E0AtanMagnitude = N3.frac (751888484710907638369) (34881305762500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (34881305762500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34881305762499999999 rfl
  have hInt5 : (1 : Int) * 34881305762500000000 < (751888484710907638369 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 717007178948407638368 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G023082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (34881305762500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (751888484710907638369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (751888484710907638369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 34881305762500000000 * (751888484710907638369 : Int) = (34881305762500000000 : Int) * 1 * (751888484710907638369 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G023082E0AtanMagnitude) = N3.frac (34881305762500000000) (751888484710907638369) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G023082E0AtanReduced = N3.frac (34881305762500000000) (751888484710907638369) := rfl
  have hInt14 : (751888484710907638369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (751888484710907638369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (34881305762500000000 : Int) * 751888484710907638369 = (34881305762500000000 : Int) * 751888484710907638369 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G023082E0AtanMagnitude) = q11EdgeS001G023082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G023082E0AtanIndex_exact : atIdx q11EdgeS001G023082E0AtanReduced = q11EdgeS001G023082E0AtanIndex := by
  have hBridge1 : q11EdgeS001G023082E0AtanReduced = N3.frac (34881305762500000000) (751888484710907638369) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (751888484710907638369 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 751888484710907638368 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (34881305762500000000 : Int) * 8 < (1 : Int) * 751888484710907638369 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 472838038610907638368 rfl
  have hBridge13 : q11EdgeS001G023082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G023082E0AtanIndex]
theorem q11EdgeS001G023082E0AtanRatio_exact : (q11EdgeS001G023082E0AtanReduced - (q11EdgeS001G023082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS001G023082E0AtanReduced * ((q11EdgeS001G023082E0AtanIndex : Rat) / 4)) = q11EdgeS001G023082E0AtanRatio := by
  have hBridge1 : q11EdgeS001G023082E0AtanReduced = N3.frac (34881305762500000000) (751888484710907638369) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G023082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G023082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G023082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G023082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (751888484710907638369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (751888484710907638369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((34881305762500000000 : Int) * 1 - (0 : Int) * 751888484710907638369) * (751888484710907638369 : Int) = (34881305762500000000 : Int) * 751888484710907638369 * 1 := rfl
  have hBridge16 : (q11EdgeS001G023082E0AtanReduced - ((q11EdgeS001G023082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (34881305762500000000) (751888484710907638369) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (751888484710907638369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (34881305762500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 751888484710907638369 * 1 := rfl
  have hBridge22 : (q11EdgeS001G023082E0AtanReduced * ((q11EdgeS001G023082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G023082E0AtanReduced * ((q11EdgeS001G023082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (751888484710907638369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (751888484710907638369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (34881305762500000000 : Int) * 1 * (751888484710907638369 : Int) = (34881305762500000000 : Int) * 751888484710907638369 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G023082E0AtanReduced - ((q11EdgeS001G023082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G023082E0AtanReduced * ((q11EdgeS001G023082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (34881305762500000000) (751888484710907638369) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G023082E0AtanRatio = N3.frac (34881305762500000000) (751888484710907638369) := rfl
  have hInt35 : (751888484710907638369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (751888484710907638369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (34881305762500000000 : Int) * 751888484710907638369 = (34881305762500000000 : Int) * 751888484710907638369 := rfl
  have hBridge38 : ((q11EdgeS001G023082E0AtanReduced - ((q11EdgeS001G023082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G023082E0AtanReduced * ((q11EdgeS001G023082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G023082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G023082E0AtanDown_exact : rdn q11EdgeS001G023082E0AtanRatio = q11EdgeS001G023082E0AtanDown := by
  have hBridge1 : q11EdgeS001G023082E0AtanRatio = N3.frac (34881305762500000000) (751888484710907638369) := rfl
  have hInt2 : 0 < (751888484710907638369 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (51008097687 : Int) * 751888484710907638369 ≤ (34881305762500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14361086839578647497 rfl
  have hInt4 : (34881305762500000000 : Int) * 1099511627776 < ((51008097687 : Int)+1) * 751888484710907638369 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 737527397871328990871 rfl
  have hBridge5 : (rdn q11EdgeS001G023082E0AtanRatio) = N3.frac (51008097687) 1099511627776 := root129_rdn_cert (51008097687 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G023082E0AtanDown = N3.frac (51008097687) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (51008097687 : Int) * 1099511627776 = (51008097687 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G023082E0AtanRatio) = q11EdgeS001G023082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G023082E0AtanUp_exact : rup q11EdgeS001G023082E0AtanRatio = q11EdgeS001G023082E0AtanUp := by
  have hBridge1 : q11EdgeS001G023082E0AtanRatio = N3.frac (34881305762500000000) (751888484710907638369) := rfl
  have hInt2 : 0 < (751888484710907638369 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((51008097688 : Int)-1) * 751888484710907638369 < (34881305762500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14361086839578647496 rfl
  have hInt4 : (34881305762500000000 : Int) * 1099511627776 ≤ (51008097688 : Int) * 751888484710907638369 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 737527397871328990872 rfl
  have hBridge5 : (rup q11EdgeS001G023082E0AtanRatio) = N3.frac (51008097688) 1099511627776 := root129_rup_cert (51008097688 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G023082E0AtanUp = N3.frac (6376012211) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (51008097688 : Int) * 137438953472 = (6376012211 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G023082E0AtanRatio) = q11EdgeS001G023082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G023082E0AtanH0 : Rat := ((993453914399019049578622815303080450448770214511655721316494067243834267835276695825862703671792433162786177210643035608557 : Rat) / (385 * 2 ^ 400))
def q11EdgeS001G023082E0AtanH1 : Rat := ((821294724925390750285134307618281913754340933985435093088116638388736863826540473268686204580539561 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS001G023082E0AtanH2 : Rat := ((135838431942055958404426527026545307012466108866901747194327195829050292557 : Rat) / (385 * 2 ^ 240))
def q11EdgeS001G023082E0AtanH3 : Rat := ((16049654627215790397483313510443075063381297773031 : Rat) / (77 * 2 ^ 160))
def q11EdgeS001G023082E0AtanH4 : Rat := ((13274767581494102109018215 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G023082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G023082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G023082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G023082E0AtanP1 : Rat := ((2601826029646534749969 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G023082E0AtanP2 : Rat := ((6769498688546250723662709469119477345500961 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G023082E0AtanP3 : Rat := ((17613057895517715445200447329135483046906476386475292647184220209 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G023082E0AtanP4 : Rat := ((45826112494229408458605914464560990593959061571662996984292823642687374005708051923521 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G023082E0AtanP5 : Rat := ((119231572324996361408381514860353931980036397122582717044938584642219566951815097217514100457292719245120849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G023082E0AtanP6 : Rat := ((310219808430858935244170386658121863789354593764475282026231780236716563986958879776084890594549906351032352978566943531404003681 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G023082E0AtanH6_exact : hsum (-q11EdgeS001G023082E0AtanDown ^ 2) 6 0 = q11EdgeS001G023082E0AtanH6 := by
  have hBridge1 : q11EdgeS001G023082E0AtanDown = N3.frac (51008097687) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (51008097687 : Int) * (51008097687 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2601826029646534749969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G023082E0AtanDown * q11EdgeS001G023082E0AtanDown) = N3.frac (2601826029646534749969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082E0AtanDown ^ 2) = (q11EdgeS001G023082E0AtanDown * q11EdgeS001G023082E0AtanDown) := pow_two q11EdgeS001G023082E0AtanDown
  have hBridge8 : (q11EdgeS001G023082E0AtanDown ^ 2) = N3.frac (2601826029646534749969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G023082E0AtanDown ^ 2)) = N3.frac (-2601826029646534749969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2601826029646534749969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G023082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G023082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G023082E0AtanH5_exact : hsum (-q11EdgeS001G023082E0AtanDown ^ 2) 5 1 = q11EdgeS001G023082E0AtanH5 := by
  have hBridge1 : q11EdgeS001G023082E0AtanDown = N3.frac (51008097687) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (51008097687 : Int) * (51008097687 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2601826029646534749969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G023082E0AtanDown * q11EdgeS001G023082E0AtanDown) = N3.frac (2601826029646534749969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082E0AtanDown ^ 2) = (q11EdgeS001G023082E0AtanDown * q11EdgeS001G023082E0AtanDown) := pow_two q11EdgeS001G023082E0AtanDown
  have hBridge8 : (q11EdgeS001G023082E0AtanDown ^ 2) = N3.frac (2601826029646534749969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G023082E0AtanDown ^ 2)) = N3.frac (-2601826029646534749969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2601826029646534749969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G023082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G023082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2601826029646534749969 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G023082E0AtanDown ^ 2)) * q11EdgeS001G023082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G023082E0AtanDown ^ 2)) * q11EdgeS001G023082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G023082E0AtanDown ^ 2)) * q11EdgeS001G023082E0AtanH6)) = q11EdgeS001G023082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G023082E0AtanDown ^ 2) 5 0 q11EdgeS001G023082E0AtanH6 q11EdgeS001G023082E0AtanH5 q11EdgeS001G023082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_3ef4b606b84d7f95 : q11EdgeS001G023082E0AtanH4 = N3.frac (13274767581494102109018215) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G023082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082E0AtanH4_exact : hsum (-q11EdgeS001G023082E0AtanDown ^ 2) 4 2 = q11EdgeS001G023082E0AtanH4 := by
  have hBridge1 : q11EdgeS001G023082E0AtanDown = N3.frac (51008097687) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (51008097687 : Int) * (51008097687 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2601826029646534749969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G023082E0AtanDown * q11EdgeS001G023082E0AtanDown) = N3.frac (2601826029646534749969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082E0AtanDown ^ 2) = (q11EdgeS001G023082E0AtanDown * q11EdgeS001G023082E0AtanDown) := pow_two q11EdgeS001G023082E0AtanDown
  have hBridge8 : (q11EdgeS001G023082E0AtanDown ^ 2) = N3.frac (2601826029646534749969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G023082E0AtanDown ^ 2)) = N3.frac (-2601826029646534749969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2601826029646534749969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G023082E0AtanH4 = N3.frac (13274767581494102109018215) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3ef4b606b84d7f95
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G023082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2601826029646534749969 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-2601826029646534749969 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G023082E0AtanDown ^ 2)) * q11EdgeS001G023082E0AtanH5) = N3.frac (-2601826029646534749969) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-2601826029646534749969 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13274767581494102109018215 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G023082E0AtanDown ^ 2)) * q11EdgeS001G023082E0AtanH5)) = N3.frac (13274767581494102109018215) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13274767581494102109018215 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13274767581494102109018215 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G023082E0AtanDown ^ 2)) * q11EdgeS001G023082E0AtanH5)) = q11EdgeS001G023082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G023082E0AtanDown ^ 2) 4 1 q11EdgeS001G023082E0AtanH5 q11EdgeS001G023082E0AtanH4 q11EdgeS001G023082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_7abf2d618ae5fe29 : q11EdgeS001G023082E0AtanH3 = N3.frac (16049654627215790397483313510443075063381297773031) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G023082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082E0AtanH3_exact : hsum (-q11EdgeS001G023082E0AtanDown ^ 2) 3 3 = q11EdgeS001G023082E0AtanH3 := by
  have hBridge1 : q11EdgeS001G023082E0AtanDown = N3.frac (51008097687) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (51008097687 : Int) * (51008097687 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2601826029646534749969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G023082E0AtanDown * q11EdgeS001G023082E0AtanDown) = N3.frac (2601826029646534749969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082E0AtanDown ^ 2) = (q11EdgeS001G023082E0AtanDown * q11EdgeS001G023082E0AtanDown) := pow_two q11EdgeS001G023082E0AtanDown
  have hBridge8 : (q11EdgeS001G023082E0AtanDown ^ 2) = N3.frac (2601826029646534749969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G023082E0AtanDown ^ 2)) = N3.frac (-2601826029646534749969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2601826029646534749969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G023082E0AtanH3 = N3.frac (16049654627215790397483313510443075063381297773031) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7abf2d618ae5fe29
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G023082E0AtanH4 = N3.frac (13274767581494102109018215) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3ef4b606b84d7f95
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2601826029646534749969 : Int) * (13274767581494102109018215 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-3837626203448814679602807062291164690565742815 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G023082E0AtanDown ^ 2)) * q11EdgeS001G023082E0AtanH4) = N3.frac (-3837626203448814679602807062291164690565742815) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-3837626203448814679602807062291164690565742815 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16049654627215790397483313510443075063381297773031 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G023082E0AtanDown ^ 2)) * q11EdgeS001G023082E0AtanH4)) = N3.frac (16049654627215790397483313510443075063381297773031) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16049654627215790397483313510443075063381297773031 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16049654627215790397483313510443075063381297773031 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G023082E0AtanDown ^ 2)) * q11EdgeS001G023082E0AtanH4)) = q11EdgeS001G023082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G023082E0AtanDown ^ 2) 3 2 q11EdgeS001G023082E0AtanH4 q11EdgeS001G023082E0AtanH3 q11EdgeS001G023082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_7843b22daf338e31 : q11EdgeS001G023082E0AtanH2 = N3.frac (135838431942055958404426527026545307012466108866901747194327195829050292557) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G023082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082E0AtanH2_exact : hsum (-q11EdgeS001G023082E0AtanDown ^ 2) 2 4 = q11EdgeS001G023082E0AtanH2 := by
  have hBridge1 : q11EdgeS001G023082E0AtanDown = N3.frac (51008097687) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (51008097687 : Int) * (51008097687 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2601826029646534749969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G023082E0AtanDown * q11EdgeS001G023082E0AtanDown) = N3.frac (2601826029646534749969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082E0AtanDown ^ 2) = (q11EdgeS001G023082E0AtanDown * q11EdgeS001G023082E0AtanDown) := pow_two q11EdgeS001G023082E0AtanDown
  have hBridge8 : (q11EdgeS001G023082E0AtanDown ^ 2) = N3.frac (2601826029646534749969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G023082E0AtanDown ^ 2)) = N3.frac (-2601826029646534749969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2601826029646534749969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G023082E0AtanH2 = N3.frac (135838431942055958404426527026545307012466108866901747194327195829050292557) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7843b22daf338e31
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G023082E0AtanH3 = N3.frac (16049654627215790397483313510443075063381297773031) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7abf2d618ae5fe29
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-2601826029646534749969 : Int) * (16049654627215790397483313510443075063381297773031 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-41758409175926994697476106131883741250030238504182516207296334096286039 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G023082E0AtanDown ^ 2)) * q11EdgeS001G023082E0AtanH3) = N3.frac (-41758409175926994697476106131883741250030238504182516207296334096286039) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-41758409175926994697476106131883741250030238504182516207296334096286039 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135838431942055958404426527026545307012466108866901747194327195829050292557 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G023082E0AtanDown ^ 2)) * q11EdgeS001G023082E0AtanH3)) = N3.frac (135838431942055958404426527026545307012466108866901747194327195829050292557) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135838431942055958404426527026545307012466108866901747194327195829050292557 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135838431942055958404426527026545307012466108866901747194327195829050292557 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G023082E0AtanDown ^ 2)) * q11EdgeS001G023082E0AtanH3)) = q11EdgeS001G023082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G023082E0AtanDown ^ 2) 2 3 q11EdgeS001G023082E0AtanH3 q11EdgeS001G023082E0AtanH2 q11EdgeS001G023082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ebab654e1b86227f : q11EdgeS001G023082E0AtanH1 = N3.frac (821294724925390750285134307618281913754340933985435093088116638388736863826540473268686204580539561) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G023082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082E0AtanH1_exact : hsum (-q11EdgeS001G023082E0AtanDown ^ 2) 1 5 = q11EdgeS001G023082E0AtanH1 := by
  have hBridge1 : q11EdgeS001G023082E0AtanDown = N3.frac (51008097687) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (51008097687 : Int) * (51008097687 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2601826029646534749969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G023082E0AtanDown * q11EdgeS001G023082E0AtanDown) = N3.frac (2601826029646534749969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082E0AtanDown ^ 2) = (q11EdgeS001G023082E0AtanDown * q11EdgeS001G023082E0AtanDown) := pow_two q11EdgeS001G023082E0AtanDown
  have hBridge8 : (q11EdgeS001G023082E0AtanDown ^ 2) = N3.frac (2601826029646534749969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G023082E0AtanDown ^ 2)) = N3.frac (-2601826029646534749969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2601826029646534749969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G023082E0AtanH1 = N3.frac (821294724925390750285134307618281913754340933985435093088116638388736863826540473268686204580539561) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ebab654e1b86227f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G023082E0AtanH2 = N3.frac (135838431942055958404426527026545307012466108866901747194327195829050292557) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7843b22daf338e31
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-2601826029646534749969 : Int) * (135838431942055958404426527026545307012466108866901747194327195829050292557 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-353427968053210478983016418998550122566769040625407780498126874272576866335379496718066296680733 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G023082E0AtanDown ^ 2)) * q11EdgeS001G023082E0AtanH2) = N3.frac (-353427968053210478983016418998550122566769040625407780498126874272576866335379496718066296680733) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-353427968053210478983016418998550122566769040625407780498126874272576866335379496718066296680733 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (821294724925390750285134307618281913754340933985435093088116638388736863826540473268686204580539561 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G023082E0AtanDown ^ 2)) * q11EdgeS001G023082E0AtanH2)) = N3.frac (821294724925390750285134307618281913754340933985435093088116638388736863826540473268686204580539561) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (821294724925390750285134307618281913754340933985435093088116638388736863826540473268686204580539561 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (821294724925390750285134307618281913754340933985435093088116638388736863826540473268686204580539561 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G023082E0AtanDown ^ 2)) * q11EdgeS001G023082E0AtanH2)) = q11EdgeS001G023082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G023082E0AtanDown ^ 2) 1 4 q11EdgeS001G023082E0AtanH2 q11EdgeS001G023082E0AtanH1 q11EdgeS001G023082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_5e8979badc312ac4 : q11EdgeS001G023082E0AtanH0 = N3.frac (993453914399019049578622815303080450448770214511655721316494067243834267835276695825862703671792433162786177210643035608557) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G023082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082E0AtanH0_exact : hsum (-q11EdgeS001G023082E0AtanDown ^ 2) 0 6 = q11EdgeS001G023082E0AtanH0 := by
  have hBridge1 : q11EdgeS001G023082E0AtanDown = N3.frac (51008097687) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (51008097687 : Int) * (51008097687 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2601826029646534749969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G023082E0AtanDown * q11EdgeS001G023082E0AtanDown) = N3.frac (2601826029646534749969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082E0AtanDown ^ 2) = (q11EdgeS001G023082E0AtanDown * q11EdgeS001G023082E0AtanDown) := pow_two q11EdgeS001G023082E0AtanDown
  have hBridge8 : (q11EdgeS001G023082E0AtanDown ^ 2) = N3.frac (2601826029646534749969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G023082E0AtanDown ^ 2)) = N3.frac (-2601826029646534749969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2601826029646534749969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G023082E0AtanH0 = N3.frac (993453914399019049578622815303080450448770214511655721316494067243834267835276695825862703671792433162786177210643035608557) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5e8979badc312ac4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G023082E0AtanH1 = N3.frac (821294724925390750285134307618281913754340933985435093088116638388736863826540473268686204580539561) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ebab654e1b86227f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-2601826029646534749969 : Int) * (821294724925390750285134307618281913754340933985435093088116638388736863826540473268686204580539561 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-712288664440757438906065918079121168166515727595331123309785024315066641207164106550757341060631940036543998864749341203 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G023082E0AtanDown ^ 2)) * q11EdgeS001G023082E0AtanH1) = N3.frac (-712288664440757438906065918079121168166515727595331123309785024315066641207164106550757341060631940036543998864749341203) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-712288664440757438906065918079121168166515727595331123309785024315066641207164106550757341060631940036543998864749341203 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (993453914399019049578622815303080450448770214511655721316494067243834267835276695825862703671792433162786177210643035608557 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G023082E0AtanDown ^ 2)) * q11EdgeS001G023082E0AtanH1)) = N3.frac (993453914399019049578622815303080450448770214511655721316494067243834267835276695825862703671792433162786177210643035608557) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (993453914399019049578622815303080450448770214511655721316494067243834267835276695825862703671792433162786177210643035608557 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (993453914399019049578622815303080450448770214511655721316494067243834267835276695825862703671792433162786177210643035608557 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G023082E0AtanDown ^ 2)) * q11EdgeS001G023082E0AtanH1)) = q11EdgeS001G023082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G023082E0AtanDown ^ 2) 0 5 q11EdgeS001G023082E0AtanH1 q11EdgeS001G023082E0AtanH0 q11EdgeS001G023082E0AtanH1_exact hBridge33
theorem q11EdgeS001G023082E0AtanP0_exact : (q11EdgeS001G023082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G023082E0AtanP0 := by
  have hBridge1 : q11EdgeS001G023082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G023082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f31be29b45fea2b1 : q11EdgeS001G023082E0AtanP1 = N3.frac (2601826029646534749969) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G023082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082E0AtanP1_exact : (q11EdgeS001G023082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G023082E0AtanP1 := by
  have hBridge1 : q11EdgeS001G023082E0AtanP1 = N3.frac (2601826029646534749969) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f31be29b45fea2b1
  have hBridge2 : q11EdgeS001G023082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G023082E0AtanDown = N3.frac (51008097687) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (51008097687 : Int) * (51008097687 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2601826029646534749969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G023082E0AtanDown * q11EdgeS001G023082E0AtanDown) = N3.frac (2601826029646534749969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082E0AtanDown ^ 2) = (q11EdgeS001G023082E0AtanDown * q11EdgeS001G023082E0AtanDown) := pow_two q11EdgeS001G023082E0AtanDown
  have hBridge10 : (q11EdgeS001G023082E0AtanDown ^ 2) = N3.frac (2601826029646534749969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2601826029646534749969 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2601826029646534749969 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G023082E0AtanP0 * (q11EdgeS001G023082E0AtanDown ^ 2)) = N3.frac (2601826029646534749969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2601826029646534749969 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2601826029646534749969 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G023082E0AtanP0 * (q11EdgeS001G023082E0AtanDown ^ 2)) = q11EdgeS001G023082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082E0AtanDown ^ 2) 0 q11EdgeS001G023082E0AtanP0 q11EdgeS001G023082E0AtanP1 q11EdgeS001G023082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_0e4f9a6b6e8dd9d7 : q11EdgeS001G023082E0AtanP2 = N3.frac (6769498688546250723662709469119477345500961) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G023082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082E0AtanP2_exact : (q11EdgeS001G023082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G023082E0AtanP2 := by
  have hBridge1 : q11EdgeS001G023082E0AtanP2 = N3.frac (6769498688546250723662709469119477345500961) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0e4f9a6b6e8dd9d7
  have hBridge2 : q11EdgeS001G023082E0AtanP1 = N3.frac (2601826029646534749969) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f31be29b45fea2b1
  have hBridge3 : q11EdgeS001G023082E0AtanDown = N3.frac (51008097687) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (51008097687 : Int) * (51008097687 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2601826029646534749969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G023082E0AtanDown * q11EdgeS001G023082E0AtanDown) = N3.frac (2601826029646534749969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082E0AtanDown ^ 2) = (q11EdgeS001G023082E0AtanDown * q11EdgeS001G023082E0AtanDown) := pow_two q11EdgeS001G023082E0AtanDown
  have hBridge10 : (q11EdgeS001G023082E0AtanDown ^ 2) = N3.frac (2601826029646534749969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2601826029646534749969 : Int) * (2601826029646534749969 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (6769498688546250723662709469119477345500961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G023082E0AtanP1 * (q11EdgeS001G023082E0AtanDown ^ 2)) = N3.frac (6769498688546250723662709469119477345500961) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6769498688546250723662709469119477345500961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (6769498688546250723662709469119477345500961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G023082E0AtanP1 * (q11EdgeS001G023082E0AtanDown ^ 2)) = q11EdgeS001G023082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082E0AtanDown ^ 2) 1 q11EdgeS001G023082E0AtanP1 q11EdgeS001G023082E0AtanP2 q11EdgeS001G023082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_7f49858ec9253c4b : q11EdgeS001G023082E0AtanP3 = N3.frac (17613057895517715445200447329135483046906476386475292647184220209) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G023082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082E0AtanP3_exact : (q11EdgeS001G023082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G023082E0AtanP3 := by
  have hBridge1 : q11EdgeS001G023082E0AtanP3 = N3.frac (17613057895517715445200447329135483046906476386475292647184220209) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7f49858ec9253c4b
  have hBridge2 : q11EdgeS001G023082E0AtanP2 = N3.frac (6769498688546250723662709469119477345500961) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0e4f9a6b6e8dd9d7
  have hBridge3 : q11EdgeS001G023082E0AtanDown = N3.frac (51008097687) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (51008097687 : Int) * (51008097687 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2601826029646534749969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G023082E0AtanDown * q11EdgeS001G023082E0AtanDown) = N3.frac (2601826029646534749969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082E0AtanDown ^ 2) = (q11EdgeS001G023082E0AtanDown * q11EdgeS001G023082E0AtanDown) := pow_two q11EdgeS001G023082E0AtanDown
  have hBridge10 : (q11EdgeS001G023082E0AtanDown ^ 2) = N3.frac (2601826029646534749969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6769498688546250723662709469119477345500961 : Int) * (2601826029646534749969 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (17613057895517715445200447329135483046906476386475292647184220209 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G023082E0AtanP2 * (q11EdgeS001G023082E0AtanDown ^ 2)) = N3.frac (17613057895517715445200447329135483046906476386475292647184220209) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17613057895517715445200447329135483046906476386475292647184220209 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (17613057895517715445200447329135483046906476386475292647184220209 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G023082E0AtanP2 * (q11EdgeS001G023082E0AtanDown ^ 2)) = q11EdgeS001G023082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082E0AtanDown ^ 2) 2 q11EdgeS001G023082E0AtanP2 q11EdgeS001G023082E0AtanP3 q11EdgeS001G023082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a03b44ef2177571e : q11EdgeS001G023082E0AtanP4 = N3.frac (45826112494229408458605914464560990593959061571662996984292823642687374005708051923521) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G023082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082E0AtanP4_exact : (q11EdgeS001G023082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G023082E0AtanP4 := by
  have hBridge1 : q11EdgeS001G023082E0AtanP4 = N3.frac (45826112494229408458605914464560990593959061571662996984292823642687374005708051923521) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a03b44ef2177571e
  have hBridge2 : q11EdgeS001G023082E0AtanP3 = N3.frac (17613057895517715445200447329135483046906476386475292647184220209) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7f49858ec9253c4b
  have hBridge3 : q11EdgeS001G023082E0AtanDown = N3.frac (51008097687) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (51008097687 : Int) * (51008097687 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2601826029646534749969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G023082E0AtanDown * q11EdgeS001G023082E0AtanDown) = N3.frac (2601826029646534749969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082E0AtanDown ^ 2) = (q11EdgeS001G023082E0AtanDown * q11EdgeS001G023082E0AtanDown) := pow_two q11EdgeS001G023082E0AtanDown
  have hBridge10 : (q11EdgeS001G023082E0AtanDown ^ 2) = N3.frac (2601826029646534749969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17613057895517715445200447329135483046906476386475292647184220209 : Int) * (2601826029646534749969 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (45826112494229408458605914464560990593959061571662996984292823642687374005708051923521 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G023082E0AtanP3 * (q11EdgeS001G023082E0AtanDown ^ 2)) = N3.frac (45826112494229408458605914464560990593959061571662996984292823642687374005708051923521) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (45826112494229408458605914464560990593959061571662996984292823642687374005708051923521 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (45826112494229408458605914464560990593959061571662996984292823642687374005708051923521 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G023082E0AtanP3 * (q11EdgeS001G023082E0AtanDown ^ 2)) = q11EdgeS001G023082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082E0AtanDown ^ 2) 3 q11EdgeS001G023082E0AtanP3 q11EdgeS001G023082E0AtanP4 q11EdgeS001G023082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_9614a653c9dba165 : q11EdgeS001G023082E0AtanP5 = N3.frac (119231572324996361408381514860353931980036397122582717044938584642219566951815097217514100457292719245120849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G023082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082E0AtanP5_exact : (q11EdgeS001G023082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G023082E0AtanP5 := by
  have hBridge1 : q11EdgeS001G023082E0AtanP5 = N3.frac (119231572324996361408381514860353931980036397122582717044938584642219566951815097217514100457292719245120849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9614a653c9dba165
  have hBridge2 : q11EdgeS001G023082E0AtanP4 = N3.frac (45826112494229408458605914464560990593959061571662996984292823642687374005708051923521) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a03b44ef2177571e
  have hBridge3 : q11EdgeS001G023082E0AtanDown = N3.frac (51008097687) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (51008097687 : Int) * (51008097687 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2601826029646534749969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G023082E0AtanDown * q11EdgeS001G023082E0AtanDown) = N3.frac (2601826029646534749969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082E0AtanDown ^ 2) = (q11EdgeS001G023082E0AtanDown * q11EdgeS001G023082E0AtanDown) := pow_two q11EdgeS001G023082E0AtanDown
  have hBridge10 : (q11EdgeS001G023082E0AtanDown ^ 2) = N3.frac (2601826029646534749969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (45826112494229408458605914464560990593959061571662996984292823642687374005708051923521 : Int) * (2601826029646534749969 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (119231572324996361408381514860353931980036397122582717044938584642219566951815097217514100457292719245120849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G023082E0AtanP4 * (q11EdgeS001G023082E0AtanDown ^ 2)) = N3.frac (119231572324996361408381514860353931980036397122582717044938584642219566951815097217514100457292719245120849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (119231572324996361408381514860353931980036397122582717044938584642219566951815097217514100457292719245120849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (119231572324996361408381514860353931980036397122582717044938584642219566951815097217514100457292719245120849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G023082E0AtanP4 * (q11EdgeS001G023082E0AtanDown ^ 2)) = q11EdgeS001G023082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082E0AtanDown ^ 2) 4 q11EdgeS001G023082E0AtanP4 q11EdgeS001G023082E0AtanP5 q11EdgeS001G023082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_2bef20a530738673 : q11EdgeS001G023082E0AtanP6 = N3.frac (310219808430858935244170386658121863789354593764475282026231780236716563986958879776084890594549906351032352978566943531404003681) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G023082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082E0AtanP6_exact : (q11EdgeS001G023082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G023082E0AtanP6 := by
  have hBridge1 : q11EdgeS001G023082E0AtanP6 = N3.frac (310219808430858935244170386658121863789354593764475282026231780236716563986958879776084890594549906351032352978566943531404003681) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_2bef20a530738673
  have hBridge2 : q11EdgeS001G023082E0AtanP5 = N3.frac (119231572324996361408381514860353931980036397122582717044938584642219566951815097217514100457292719245120849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9614a653c9dba165
  have hBridge3 : q11EdgeS001G023082E0AtanDown = N3.frac (51008097687) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (51008097687 : Int) * (51008097687 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2601826029646534749969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G023082E0AtanDown * q11EdgeS001G023082E0AtanDown) = N3.frac (2601826029646534749969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082E0AtanDown ^ 2) = (q11EdgeS001G023082E0AtanDown * q11EdgeS001G023082E0AtanDown) := pow_two q11EdgeS001G023082E0AtanDown
  have hBridge10 : (q11EdgeS001G023082E0AtanDown ^ 2) = N3.frac (2601826029646534749969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (119231572324996361408381514860353931980036397122582717044938584642219566951815097217514100457292719245120849 : Int) * (2601826029646534749969 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (310219808430858935244170386658121863789354593764475282026231780236716563986958879776084890594549906351032352978566943531404003681 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G023082E0AtanP5 * (q11EdgeS001G023082E0AtanDown ^ 2)) = N3.frac (310219808430858935244170386658121863789354593764475282026231780236716563986958879776084890594549906351032352978566943531404003681) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (310219808430858935244170386658121863789354593764475282026231780236716563986958879776084890594549906351032352978566943531404003681 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (310219808430858935244170386658121863789354593764475282026231780236716563986958879776084890594549906351032352978566943531404003681 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G023082E0AtanP5 * (q11EdgeS001G023082E0AtanDown ^ 2)) = q11EdgeS001G023082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082E0AtanDown ^ 2) 5 q11EdgeS001G023082E0AtanP5 q11EdgeS001G023082E0AtanP6 q11EdgeS001G023082E0AtanP5_exact hBridge19
def q11EdgeS001G023082E0AtanSeries : QI := ⟨((796397444614115620017304677968369403675873123974685267567726308935671351674786556369630596296496468588460553752405417069241449104315485413569978109529410074697 : Rat) / (5005 * 2 ^ 520)), ((796397444629739983695902384606866938584604636881088956362552963799549749293709117892556472808092845560675956173722383231127269253627418679373308435471193507767 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS001G023082E0AtanShifted : QI := ⟨((796397444614115620017304677968369403675873123974685267567726308935671351674786556369630596296496468588460553752405417069241449104315485413569978109529410074697 : Rat) / (5005 * 2 ^ 520)), ((796397444629739983695902384606866938584604636881088956362552963799549749293709117892556472808092845560675956173722383231127269253627418679373308435471193507767 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS001G023082E0AtanPositive : QI := ⟨((499507101527223121717601848301069637036791754173882882046963195240306248785697926711663580252076753371935638405294940978501340389286451654691977335915545771136994747438531173 : Rat) / (95462799072265625 * 2 ^ 520)), ((499507101527521132806249566489563018326606561048251733163637818044126315362731366072396326101569008550852549147579590184301191620777499275503302775383705216685525946493107611 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS001G023082E0AtanValue : QI := ⟨((419034318545 : Rat) / 274877906944), ((838068637091 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_286257a7ad362326 : q11EdgeS001G023082E0AtanSeries.lo = N3.frac (796397444614115620017304677968369403675873123974685267567726308935671351674786556369630596296496468588460553752405417069241449104315485413569978109529410074697) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G023082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8793d053ca12b53a : q11EdgeS001G023082E0AtanSeries.hi = N3.frac (796397444629739983695902384606866938584604636881088956362552963799549749293709117892556472808092845560675956173722383231127269253627418679373308435471193507767) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G023082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082E0AtanSeries_exact : atser q11EdgeS001G023082E0AtanRatio = q11EdgeS001G023082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G023082E0AtanRatio q11EdgeS001G023082E0AtanDown q11EdgeS001G023082E0AtanUp q11EdgeS001G023082E0AtanH0 q11EdgeS001G023082E0AtanP6 q11EdgeS001G023082E0AtanSeries
    q11EdgeS001G023082E0AtanDown_exact q11EdgeS001G023082E0AtanUp_exact q11EdgeS001G023082E0AtanH0_exact q11EdgeS001G023082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G023082E0AtanDown = N3.frac (51008097687) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G023082E0AtanUp = N3.frac (6376012211) (137438953472) := rfl
  have hBridge6 : q11EdgeS001G023082E0AtanH0 = N3.frac (993453914399019049578622815303080450448770214511655721316494067243834267835276695825862703671792433162786177210643035608557) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5e8979badc312ac4
  have hBridge7 : q11EdgeS001G023082E0AtanP6 = N3.frac (310219808430858935244170386658121863789354593764475282026231780236716563986958879776084890594549906351032352978566943531404003681) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_2bef20a530738673
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (51008097687 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51008097687 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G023082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (51008097687 : Int) * (993453914399019049578622815303080450448770214511655721316494067243834267835276695825862703671792433162786177210643035608557 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (50674194313197699577880288749906486128510834090826480033024177626329445182179915725360189929940722017154815700253773136407494949107659 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G023082E0AtanDown * q11EdgeS001G023082E0AtanH0) = N3.frac (50674194313197699577880288749906486128510834090826480033024177626329445182179915725360189929940722017154815700253773136407494949107659) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (51008097687 : Int) * (310219808430858935244170386658121863789354593764475282026231780236716563986958879776084890594549906351032352978566943531404003681 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (15823722292883678754251450279930041500117907109420556255890905942818354479977784733670626785851509132950159974028208072918868172023355585847 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G023082E0AtanDown * q11EdgeS001G023082E0AtanP6) = N3.frac (15823722292883678754251450279930041500117907109420556255890905942818354479977784733670626785851509132950159974028208072918868172023355585847) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (15823722292883678754251450279930041500117907109420556255890905942818354479977784733670626785851509132950159974028208072918868172023355585847 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (15823722292883678754251450279930041500117907109420556255890905942818354479977784733670626785851509132950159974028208072918868172023355585847 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G023082E0AtanDown * q11EdgeS001G023082E0AtanP6) / (13 : Rat)) = N3.frac (15823722292883678754251450279930041500117907109420556255890905942818354479977784733670626785851509132950159974028208072918868172023355585847) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((50674194313197699577880288749906486128510834090826480033024177626329445182179915725360189929940722017154815700253773136407494949107659 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (15823722292883678754251450279930041500117907109420556255890905942818354479977784733670626785851509132950159974028208072918868172023355585847 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (796397444614115620017304677968369403675873123974685267567726308935671351674786556369630596296496468588460553752405417069241449104315485413569978109529410074697 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G023082E0AtanDown * q11EdgeS001G023082E0AtanH0) - ((q11EdgeS001G023082E0AtanDown * q11EdgeS001G023082E0AtanP6) / (13 : Rat))) = N3.frac (796397444614115620017304677968369403675873123974685267567726308935671351674786556369630596296496468588460553752405417069241449104315485413569978109529410074697) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((50674194313197699577880288749906486128510834090826480033024177626329445182179915725360189929940722017154815700253773136407494949107659 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (15823722292883678754251450279930041500117907109420556255890905942818354479977784733670626785851509132950159974028208072918868172023355585847 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (796397444614115632201570843488802044449489839520817222658514783189499668710784132339763545879390713514843178858067449440864629106035701561098470567513211176887 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G023082E0AtanDown * q11EdgeS001G023082E0AtanH0) + ((q11EdgeS001G023082E0AtanDown * q11EdgeS001G023082E0AtanP6) / (13 : Rat))) = N3.frac (796397444614115632201570843488802044449489839520817222658514783189499668710784132339763545879390713514843178858067449440864629106035701561098470567513211176887) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((6376012211 : Int) * 1099511627776 - (51008097687 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G023082E0AtanUp - q11EdgeS001G023082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((796397444614115632201570843488802044449489839520817222658514783189499668710784132339763545879390713514843178858067449440864629106035701561098470567513211176887 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (796397444629739983695902384606866938584604636881088956362552963799549749293709117892556472808092845560675956173722383231127269253627418679373308435471193507767 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G023082E0AtanDown * q11EdgeS001G023082E0AtanH0) + ((q11EdgeS001G023082E0AtanDown * q11EdgeS001G023082E0AtanP6) / (13 : Rat))) + (q11EdgeS001G023082E0AtanUp - q11EdgeS001G023082E0AtanDown)) = N3.frac (796397444629739983695902384606866938584604636881088956362552963799549749293709117892556472808092845560675956173722383231127269253627418679373308435471193507767) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G023082E0AtanSeries.lo = N3.frac (796397444614115620017304677968369403675873123974685267567726308935671351674786556369630596296496468588460553752405417069241449104315485413569978109529410074697) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_286257a7ad362326
  have hBridge52 : q11EdgeS001G023082E0AtanSeries.hi = N3.frac (796397444629739983695902384606866938584604636881088956362552963799549749293709117892556472808092845560675956173722383231127269253627418679373308435471193507767) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8793d053ca12b53a
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (796397444614115620017304677968369403675873123974685267567726308935671351674786556369630596296496468588460553752405417069241449104315485413569978109529410074697 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (796397444614115620017304677968369403675873123974685267567726308935671351674786556369630596296496468588460553752405417069241449104315485413569978109529410074697 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G023082E0AtanDown * q11EdgeS001G023082E0AtanH0) - ((q11EdgeS001G023082E0AtanDown * q11EdgeS001G023082E0AtanP6) / (13 : Rat))) = q11EdgeS001G023082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (796397444629739983695902384606866938584604636881088956362552963799549749293709117892556472808092845560675956173722383231127269253627418679373308435471193507767 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (796397444629739983695902384606866938584604636881088956362552963799549749293709117892556472808092845560675956173722383231127269253627418679373308435471193507767 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G023082E0AtanDown * q11EdgeS001G023082E0AtanH0) + ((q11EdgeS001G023082E0AtanDown * q11EdgeS001G023082E0AtanP6) / (13 : Rat))) + (q11EdgeS001G023082E0AtanUp - q11EdgeS001G023082E0AtanDown)) = q11EdgeS001G023082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_1cebba2edf785c74 : q11EdgeS001G023082E0AtanShifted.lo = N3.frac (796397444614115620017304677968369403675873123974685267567726308935671351674786556369630596296496468588460553752405417069241449104315485413569978109529410074697) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G023082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1ab2e86ee12c0e17 : q11EdgeS001G023082E0AtanShifted.hi = N3.frac (796397444629739983695902384606866938584604636881088956362552963799549749293709117892556472808092845560675956173722383231127269253627418679373308435471193507767) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G023082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082E0AtanShifted_exact : atanS q11EdgeS001G023082E0AtanReduced = q11EdgeS001G023082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G023082E0AtanReduced q11EdgeS001G023082E0AtanRatio q11EdgeS001G023082E0AtanIndex q11EdgeS001G023082E0AtanSeries q11EdgeS001G023082E0AtanShifted
    q11EdgeS001G023082E0AtanIndex_exact q11EdgeS001G023082E0AtanRatio_exact q11EdgeS001G023082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G023082E0AtanSeries.lo = N3.frac (796397444614115620017304677968369403675873123974685267567726308935671351674786556369630596296496468588460553752405417069241449104315485413569978109529410074697) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_286257a7ad362326
  have hBridge5 : q11EdgeS001G023082E0AtanSeries.hi = N3.frac (796397444629739983695902384606866938584604636881088956362552963799549749293709117892556472808092845560675956173722383231127269253627418679373308435471193507767) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8793d053ca12b53a
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (796397444614115620017304677968369403675873123974685267567726308935671351674786556369630596296496468588460553752405417069241449104315485413569978109529410074697 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (796397444614115620017304677968369403675873123974685267567726308935671351674786556369630596296496468588460553752405417069241449104315485413569978109529410074697 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G023082E0AtanSeries.lo) = N3.frac (796397444614115620017304677968369403675873123974685267567726308935671351674786556369630596296496468588460553752405417069241449104315485413569978109529410074697) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (796397444629739983695902384606866938584604636881088956362552963799549749293709117892556472808092845560675956173722383231127269253627418679373308435471193507767 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (796397444629739983695902384606866938584604636881088956362552963799549749293709117892556472808092845560675956173722383231127269253627418679373308435471193507767 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G023082E0AtanSeries.hi) = N3.frac (796397444629739983695902384606866938584604636881088956362552963799549749293709117892556472808092845560675956173722383231127269253627418679373308435471193507767) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G023082E0AtanShifted.lo = N3.frac (796397444614115620017304677968369403675873123974685267567726308935671351674786556369630596296496468588460553752405417069241449104315485413569978109529410074697) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1cebba2edf785c74
  have hBridge17 : q11EdgeS001G023082E0AtanShifted.hi = N3.frac (796397444629739983695902384606866938584604636881088956362552963799549749293709117892556472808092845560675956173722383231127269253627418679373308435471193507767) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1ab2e86ee12c0e17
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (796397444614115620017304677968369403675873123974685267567726308935671351674786556369630596296496468588460553752405417069241449104315485413569978109529410074697 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (796397444614115620017304677968369403675873123974685267567726308935671351674786556369630596296496468588460553752405417069241449104315485413569978109529410074697 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G023082E0AtanSeries.lo) = q11EdgeS001G023082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (796397444629739983695902384606866938584604636881088956362552963799549749293709117892556472808092845560675956173722383231127269253627418679373308435471193507767 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (796397444629739983695902384606866938584604636881088956362552963799549749293709117892556472808092845560675956173722383231127269253627418679373308435471193507767 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G023082E0AtanSeries.hi) = q11EdgeS001G023082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G023082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_d8f9849ebcfb20cc : q11EdgeS001G023082E0AtanPositive.lo = N3.frac (499507101527223121717601848301069637036791754173882882046963195240306248785697926711663580252076753371935638405294940978501340389286451654691977335915545771136994747438531173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G023082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_59cd982d1a98e785 : q11EdgeS001G023082E0AtanPositive.hi = N3.frac (499507101527521132806249566489563018326606561048251733163637818044126315362731366072396326101569008550852549147579590184301191620777499275503302775383705216685525946493107611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G023082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082E0AtanPositive_exact : atanP q11EdgeS001G023082E0AtanMagnitude = q11EdgeS001G023082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G023082E0AtanMagnitude q11EdgeS001G023082E0AtanReduced q11EdgeS001G023082E0AtanShifted q11EdgeS001G023082E0AtanPositive
    q11EdgeS001G023082E0AtanReduced_exact q11EdgeS001G023082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G023082E0AtanMagnitude = N3.frac (751888484710907638369) (34881305762500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (34881305762500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34881305762499999999 rfl
  have hInt7 : (1 : Int) * 34881305762500000000 < (751888484710907638369 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 717007178948407638368 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G023082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G023082E0AtanShifted.lo = N3.frac (796397444614115620017304677968369403675873123974685267567726308935671351674786556369630596296496468588460553752405417069241449104315485413569978109529410074697) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1cebba2edf785c74
  have hBridge24 : q11EdgeS001G023082E0AtanShifted.hi = N3.frac (796397444629739983695902384606866938584604636881088956362552963799549749293709117892556472808092845560675956173722383231127269253627418679373308435471193507767) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1ab2e86ee12c0e17
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (796397444629739983695902384606866938584604636881088956362552963799549749293709117892556472808092845560675956173722383231127269253627418679373308435471193507767 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (499507101527223121717601848301069637036791754173882882046963195240306248785697926711663580252076753371935638405294940978501340389286451654691977335915545771136994747438531173 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G023082E0AtanShifted.hi) = N3.frac (499507101527223121717601848301069637036791754173882882046963195240306248785697926711663580252076753371935638405294940978501340389286451654691977335915545771136994747438531173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (796397444614115620017304677968369403675873123974685267567726308935671351674786556369630596296496468588460553752405417069241449104315485413569978109529410074697 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (499507101527521132806249566489563018326606561048251733163637818044126315362731366072396326101569008550852549147579590184301191620777499275503302775383705216685525946493107611 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G023082E0AtanShifted.lo) = N3.frac (499507101527521132806249566489563018326606561048251733163637818044126315362731366072396326101569008550852549147579590184301191620777499275503302775383705216685525946493107611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G023082E0AtanPositive.lo = N3.frac (499507101527223121717601848301069637036791754173882882046963195240306248785697926711663580252076753371935638405294940978501340389286451654691977335915545771136994747438531173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d8f9849ebcfb20cc
  have hBridge46 : q11EdgeS001G023082E0AtanPositive.hi = N3.frac (499507101527521132806249566489563018326606561048251733163637818044126315362731366072396326101569008550852549147579590184301191620777499275503302775383705216685525946493107611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_59cd982d1a98e785
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (499507101527223121717601848301069637036791754173882882046963195240306248785697926711663580252076753371935638405294940978501340389286451654691977335915545771136994747438531173 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (499507101527223121717601848301069637036791754173882882046963195240306248785697926711663580252076753371935638405294940978501340389286451654691977335915545771136994747438531173 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G023082E0AtanShifted.hi) = q11EdgeS001G023082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (499507101527521132806249566489563018326606561048251733163637818044126315362731366072396326101569008550852549147579590184301191620777499275503302775383705216685525946493107611 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (499507101527521132806249566489563018326606561048251733163637818044126315362731366072396326101569008550852549147579590184301191620777499275503302775383705216685525946493107611 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G023082E0AtanShifted.lo) = q11EdgeS001G023082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G023082E0AtanValue_exact : atanI q11EdgeS001G023082E0AtanArgument = q11EdgeS001G023082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G023082E0AtanArgument q11EdgeS001G023082E0AtanMagnitude q11EdgeS001G023082E0AtanPositive q11EdgeS001G023082E0AtanValue
    q11EdgeS001G023082E0AtanMagnitude_exact q11EdgeS001G023082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G023082E0AtanArgument = N3.frac (751888484710907638369) (34881305762500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (34881305762500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34881305762499999999 rfl
  have hInt7 : (0 : Int) * 34881305762500000000 ≤ (751888484710907638369 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 751888484710907638369 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G023082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G023082E0AtanPositive.lo = N3.frac (499507101527223121717601848301069637036791754173882882046963195240306248785697926711663580252076753371935638405294940978501340389286451654691977335915545771136994747438531173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d8f9849ebcfb20cc
  have hBridge10 : q11EdgeS001G023082E0AtanPositive.hi = N3.frac (499507101527521132806249566489563018326606561048251733163637818044126315362731366072396326101569008550852549147579590184301191620777499275503302775383705216685525946493107611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_59cd982d1a98e785
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1676137274180 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (499507101527223121717601848301069637036791754173882882046963195240306248785697926711663580252076753371935638405294940978501340389286451654691977335915545771136994747438531173 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 239003040762771741879245837605260313331602604958991286256009645106290894501455150207540694367412612378497768206629922794165678804397708970671219878391085048901416527748661248 rfl
  have hInt13 : (499507101527223121717601848301069637036791754173882882046963195240306248785697926711663580252076753371935638405294940978501340389286451654691977335915545771136994747438531173 : Int) * 1099511627776 < ((1676137274180 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 88663359087632059309074451047182361805283263849919499171267820840132098518652772736274641874410393752305988874538840313856968575845418873966965733305452551098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS001G023082E0AtanPositive.lo) = N3.frac (1676137274180) 1099511627776 := root129_rdn_cert (1676137274180 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1676137274182 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (499507101527521132806249566489563018326606561048251733163637818044126315362731366072396326101569008550852549147579590184301191620777499275503302775383705216685525946493107611 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 239003298086718400749405203919318354219086960075990316007742692286597310184397472345062753001688253150389092531601207281502992553947028851747581964469723327319828135344603135 rfl
  have hInt17 : (499507101527521132806249566489563018326606561048251733163637818044126315362731366072396326101569008550852549147579590184301191620777499275503302775383705216685525946493107611 : Int) * 1099511627776 ≤ (1676137274182 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 88663101763685400438915084733124320917798908732920469419534773659825682835710450598752583240134752980414664549567555826519654826296098992890603647226814272680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS001G023082E0AtanPositive.hi) = N3.frac (1676137274182) 1099511627776 := root129_rup_cert (1676137274182 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G023082E0AtanValue.lo = N3.frac (419034318545) (274877906944) := rfl
  have hBridge20 : q11EdgeS001G023082E0AtanValue.hi = N3.frac (838068637091) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1676137274180 : Int) * 274877906944 = (419034318545 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G023082E0AtanPositive.lo) = q11EdgeS001G023082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1676137274182 : Int) * 549755813888 = (838068637091 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G023082E0AtanPositive.hi) = q11EdgeS001G023082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G023082E0 : EV := ⟨⟨((-138804648405 : Rat) / 1099511627776), ((-138804648123 : Rat) / 1099511627776)⟩, ⟨((963925877597 : Rat) / 1099511627776), ((481962938857 : Rat) / 549755813888)⟩, ⟨((419034318545 : Rat) / 274877906944), ((838068637091 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G023082E0AtU_exact : edge q11EdgeS001G023082E0U q11EdgeS001G023082Y = q11EdgeS001G023082E0 := by
  refine q11Edge082_exact q11EdgeS001G023082E0U q11EdgeS001G023082Y q11EdgeS001G023082E0LogArgument q11EdgeS001G023082E0AtanArgument q11EdgeS001G023082E0LogValue q11EdgeS001G023082E0AtanValue q11EdgeS001G023082E0
    q11EdgeS001G023082E0LogArgument_exact q11EdgeS001G023082E0AtanArgument_exact q11EdgeS001G023082E0LogValue_exact q11EdgeS001G023082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G023082E0U = N3.frac (751888484710907638369) (313242445333504405000) := rfl
  have hBridge5 : q11EdgeS001G023082Y = N3.frac (6976261152500000) (62648489066700881) := rfl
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
  have hInt17 : 0 < (313242445333504405000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 313242445333504404999 rfl
  have hInt18 : (0 : Int) * 313242445333504405000 ≤ (751888484710907638369 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 751888484710907638369 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G023082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62648489066700881 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62648489066700880 rfl
  have hInt22 : (0 : Int) * 62648489066700881 ≤ (6976261152500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6976261152500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G023082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G023082E0LogValue.lo = N3.frac (963925877597) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G023082E0LogValue.hi = N3.frac (481962938857) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (963925877597 : Int) * (1099511627776 : Int) = (963925877597 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082E0LogValue.lo) = N3.frac (963925877597) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (481962938857 : Int) * (549755813888 : Int) = (481962938857 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082E0LogValue.hi) = N3.frac (481962938857) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G023082E0AtanValue.lo = N3.frac (419034318545) (274877906944) := rfl
  have hBridge37 : q11EdgeS001G023082E0AtanValue.hi = N3.frac (838068637091) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((963925877597 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-135585750179 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082E0LogValue.lo) - (1 : Rat)) = N3.frac (-135585750179) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (313242445333504405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (344413710957176123532016353280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (751888484710907638369 : Int) * (-135585750179 : Int) * (344413710957176123532016353280000 : Int) = (-101945364250479984092242109018051 : Int) * 313242445333504405000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G023082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082E0LogValue.lo) - (1 : Rat))) = N3.frac (-101945364250479984092242109018051) (344413710957176123532016353280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62648489066700881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (538146423370587693018775552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (6976261152500000 : Int) * (419034318545 : Int) * (538146423370587693018775552 : Int) = (91352901188431056972265625 : Int) * 62648489066700881 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS001G023082Y * q11EdgeS001G023082E0AtanValue.lo) = N3.frac (91352901188431056972265625) (538146423370587693018775552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (344413710957176123532016353280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (538146423370587693018775552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (344413710957176123532016353280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-101945364250479984092242109018051 : Int) * 538146423370587693018775552 + (91352901188431056972265625 : Int) * 344413710957176123532016353280000) * (344413710957176123532016353280000 : Int) = (-43479507489884107629992109018051 : Int) * 344413710957176123532016353280000 * 538146423370587693018775552 := rfl
  have hBridge57 : ((q11EdgeS001G023082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS001G023082Y * q11EdgeS001G023082E0AtanValue.lo)) = N3.frac (-43479507489884107629992109018051) (344413710957176123532016353280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((481962938857 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-67792875031 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082E0LogValue.hi) - (1 : Rat)) = N3.frac (-67792875031) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (313242445333504405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (172206855478588061766008176640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (751888484710907638369 : Int) * (-67792875031 : Int) * (172206855478588061766008176640000 : Int) = (-50972682081254515690532957664439 : Int) * 313242445333504405000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS001G023082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082E0LogValue.hi) - (1 : Rat))) = N3.frac (-50972682081254515690532957664439) (172206855478588061766008176640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62648489066700881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1076292846741175386037551104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (6976261152500000 : Int) * (838068637091 : Int) * (1076292846741175386037551104 : Int) = (182705802377080122105546875 : Int) * 62648489066700881 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G023082Y * q11EdgeS001G023082E0AtanValue.hi) = N3.frac (182705802377080122105546875) (1076292846741175386037551104) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (172206855478588061766008176640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1076292846741175386037551104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (172206855478588061766008176640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-50972682081254515690532957664439 : Int) * 1076292846741175386037551104 + (182705802377080122105546875 : Int) * 172206855478588061766008176640000) * (172206855478588061766008176640000 : Int) = (-21739753700921696153645457664439 : Int) * 172206855478588061766008176640000 * 1076292846741175386037551104 := rfl
  have hBridge77 : ((q11EdgeS001G023082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS001G023082Y * q11EdgeS001G023082E0AtanValue.hi)) = N3.frac (-21739753700921696153645457664439) (172206855478588061766008176640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (344413710957176123532016353280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-138804648405 : Int) * 344413710957176123532016353280000 ≤ (-43479507489884107629992109018051 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 170868804676571373268164541415424 rfl
  have hInt80 : (-43479507489884107629992109018051 : Int) * 1099511627776 < ((-138804648405 : Int)+1) * 344413710957176123532016353280000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 173544906280604750263851811864575 rfl
  have hBridge81 : (rdn ((q11EdgeS001G023082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS001G023082Y * q11EdgeS001G023082E0AtanValue.lo))) = N3.frac (-138804648405) 1099511627776 := root129_rdn_cert (-138804648405 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (172206855478588061766008176640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-138804648123 : Int)-1) * 172206855478588061766008176640000 < (-21739753700921696153645457664439 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 96203120368347629606216543502335 rfl
  have hInt84 : (-21739753700921696153645457664439 : Int) * 1099511627776 ≤ (-138804648123 : Int) * 172206855478588061766008176640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 76003735110240432159791633137664 rfl
  have hBridge85 : (rup ((q11EdgeS001G023082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS001G023082Y * q11EdgeS001G023082E0AtanValue.hi))) = N3.frac (-138804648123) 1099511627776 := root129_rup_cert (-138804648123 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G023082E0.g.lo = N3.frac (-138804648405) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-138804648405 : Int) * 1099511627776 = (-138804648405 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G023082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS001G023082Y * q11EdgeS001G023082E0AtanValue.lo))) = q11EdgeS001G023082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G023082E0.g.hi = N3.frac (-138804648123) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-138804648123 : Int) * 1099511627776 = (-138804648123 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G023082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS001G023082Y * q11EdgeS001G023082E0AtanValue.hi))) = q11EdgeS001G023082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G023082E0.l.lo = N3.frac (963925877597) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (963925877597 : Int) * 1099511627776 = (963925877597 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082E0LogValue.lo) = q11EdgeS001G023082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G023082E0.l.hi = N3.frac (481962938857) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (481962938857 : Int) * 549755813888 = (481962938857 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082E0LogValue.hi) = q11EdgeS001G023082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G023082E0.a.lo = N3.frac (419034318545) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (419034318545 : Int) * 274877906944 = (419034318545 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS001G023082E0AtanValue.lo = q11EdgeS001G023082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G023082E0.a.hi = N3.frac (838068637091) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (838068637091 : Int) * 549755813888 = (838068637091 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G023082E0AtanValue.hi = q11EdgeS001G023082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G023082E0_exact : edge (q11EdgeS001G023082X) q11EdgeS001G023082Y = q11EdgeS001G023082E0 := by
  rw [q11EdgeS001G023082E0U_exact]
  exact q11EdgeS001G023082E0AtU_exact

end Li2Lean.P0.Q11Data
end
