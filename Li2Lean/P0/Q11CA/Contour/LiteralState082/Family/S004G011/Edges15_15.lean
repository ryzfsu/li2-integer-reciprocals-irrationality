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
def q11EdgeS004G011082E2U : Rat := ((882715467086025510409 : Rat) / 5534501224497244205000)
def q11EdgeS004G011082E2LogArgument : Rat := ((14794075952762891863399087980447128967347281 : Rat) / 30630703803961495498646065639406082025000000)
def q11EdgeS004G011082E2AtanArgument : Rat := ((882715467086025510409 : Rat) / 3743646532050000000000)
theorem q11EdgeS004G011082E2U_exact : q11EdgeS004G011082X - 2 = q11EdgeS004G011082E2U := by
  have hBridge1 : q11EdgeS004G011082X = N3.frac (11951717916080513920409) (5534501224497244205000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (5534501224497244205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5534501224497244205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11951717916080513920409 : Int) * 1 - (2 : Int) * 5534501224497244205000) * (5534501224497244205000 : Int) = (882715467086025510409 : Int) * 5534501224497244205000 * 1 := rfl
  have hBridge7 : (q11EdgeS004G011082X - (2 : Rat)) = N3.frac (882715467086025510409) (5534501224497244205000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G011082E2U = N3.frac (882715467086025510409) (5534501224497244205000) := rfl
  have hInt9 : (5534501224497244205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5534501224497244205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (882715467086025510409 : Int) * 5534501224497244205000 = (882715467086025510409 : Int) * 5534501224497244205000 := rfl
  have hBridge12 : (q11EdgeS004G011082X - (2 : Rat)) = q11EdgeS004G011082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G011082E2LogArgument_exact : q11EdgeS004G011082E2U ^ 2 + q11EdgeS004G011082Y ^ 2 = q11EdgeS004G011082E2LogArgument := by
  have hBridge1 : q11EdgeS004G011082E2U = N3.frac (882715467086025510409) (5534501224497244205000) := rfl
  have hInt2 : (5534501224497244205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5534501224497244205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (30630703803961495498646065639406082025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (882715467086025510409 : Int) * (882715467086025510409 : Int) * (30630703803961495498646065639406082025000000 : Int) = (779186595832900186196587980447128967347281 : Int) * 5534501224497244205000 * 5534501224497244205000 := rfl
  have hBridge6 : (q11EdgeS004G011082E2U * q11EdgeS004G011082E2U) = N3.frac (779186595832900186196587980447128967347281) (30630703803961495498646065639406082025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082E2U ^ 2) = (q11EdgeS004G011082E2U * q11EdgeS004G011082E2U) := pow_two q11EdgeS004G011082E2U
  have hBridge8 : (q11EdgeS004G011082E2U ^ 2) = N3.frac (779186595832900186196587980447128967347281) (30630703803961495498646065639406082025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082Y = N3.frac (748729306410000000) (1106900244899448841) := rfl
  have hInt10 : (1106900244899448841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1106900244899448841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1225228152158459819945842625576243281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (748729306410000000 : Int) * (748729306410000000 : Int) * (1225228152158459819945842625576243281 : Int) = (560595574277199667088100000000000000 : Int) * 1106900244899448841 * 1106900244899448841 := rfl
  have hBridge14 : (q11EdgeS004G011082Y * q11EdgeS004G011082Y) = N3.frac (560595574277199667088100000000000000) (1225228152158459819945842625576243281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G011082Y ^ 2) = (q11EdgeS004G011082Y * q11EdgeS004G011082Y) := pow_two q11EdgeS004G011082Y
  have hBridge16 : (q11EdgeS004G011082Y ^ 2) = N3.frac (560595574277199667088100000000000000) (1225228152158459819945842625576243281) := hBridge15.trans hBridge14
  have hInt17 : (30630703803961495498646065639406082025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1225228152158459819945842625576243281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (30630703803961495498646065639406082025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((779186595832900186196587980447128967347281 : Int) * 1225228152158459819945842625576243281 + (560595574277199667088100000000000000 : Int) * 30630703803961495498646065639406082025000000) * (30630703803961495498646065639406082025000000 : Int) = (14794075952762891863399087980447128967347281 : Int) * 30630703803961495498646065639406082025000000 * 1225228152158459819945842625576243281 := rfl
  have hBridge21 : ((q11EdgeS004G011082E2U ^ 2) + (q11EdgeS004G011082Y ^ 2)) = N3.frac (14794075952762891863399087980447128967347281) (30630703803961495498646065639406082025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G011082E2LogArgument = N3.frac (14794075952762891863399087980447128967347281) (30630703803961495498646065639406082025000000) := rfl
  have hInt23 : (30630703803961495498646065639406082025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (30630703803961495498646065639406082025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14794075952762891863399087980447128967347281 : Int) * 30630703803961495498646065639406082025000000 = (14794075952762891863399087980447128967347281 : Int) * 30630703803961495498646065639406082025000000 := rfl
  have hBridge26 : ((q11EdgeS004G011082E2U ^ 2) + (q11EdgeS004G011082Y ^ 2)) = q11EdgeS004G011082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G011082E2AtanArgument_exact : q11EdgeS004G011082E2U / q11EdgeS004G011082Y = q11EdgeS004G011082E2AtanArgument := by
  have hBridge1 : q11EdgeS004G011082E2U = N3.frac (882715467086025510409) (5534501224497244205000) := rfl
  have hBridge2 : q11EdgeS004G011082Y = N3.frac (748729306410000000) (1106900244899448841) := rfl
  have hInt3 : (5534501224497244205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1106900244899448841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3743646532050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (748729306410000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (882715467086025510409 : Int) * 1106900244899448841 * (3743646532050000000000 : Int) = (882715467086025510409 : Int) * 5534501224497244205000 * (748729306410000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G011082E2U / q11EdgeS004G011082Y) = N3.frac (882715467086025510409) (3743646532050000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G011082E2AtanArgument = N3.frac (882715467086025510409) (3743646532050000000000) := rfl
  have hInt10 : (3743646532050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3743646532050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (882715467086025510409 : Int) * 3743646532050000000000 = (882715467086025510409 : Int) * 3743646532050000000000 := rfl
  have hBridge13 : (q11EdgeS004G011082E2U / q11EdgeS004G011082Y) = q11EdgeS004G011082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G011082E2LogK : Int := -1
def q11EdgeS004G011082E2LogDown : Rat := ((531044230533 : Rat) / 549755813888)
def q11EdgeS004G011082E2LogUp : Rat := ((1062088461067 : Rat) / 1099511627776)
def q11EdgeS004G011082E2LogY : Rat := ((-18711583355 : Rat) / 1080800044421)
theorem q11EdgeS004G011082E2LogK_exact : logRed q11EdgeS004G011082E2LogArgument = q11EdgeS004G011082E2LogK := by
  have hBridge1 : q11EdgeS004G011082E2LogArgument = N3.frac (14794075952762891863399087980447128967347281) (30630703803961495498646065639406082025000000) := rfl
  have hInt2 : (30630703803961495498646065639406082025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-1877250984988736454045748272423130945540879 : Int) * 14794075952762891863399087980447128967347281 + (906678273932788856348931186783251447416415 : Int) * 30630703803961495498646065639406082025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G011082E2LogArgument.num = (14794075952762891863399087980447128967347281 : Int) ∧ q11EdgeS004G011082E2LogArgument.den = (30630703803961495498646065639406082025000000 : Nat) := N3.canonical hInt2 (-1877250984988736454045748272423130945540879) (906678273932788856348931186783251447416415) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 14794075952762891863399087980447128967347281 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (14794075952762891863399087980447128967347281 : Nat) < 2 ^ (143 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 14794075952762891863399087980447128967347281 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 30630703803961495498646065639406082025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (30630703803961495498646065639406082025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 30630703803961495498646065639406082025000000 = 144 := N3.log2 hInt8 hInt9
  have hInt11 : (-1 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt12 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge13 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge13]
  have hBridge16 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge15
  have hBridge17 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge16.trans hBridge14
  have hInt18 : (30630703803961495498646065639406082025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15315351901980747749323032819703041012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14794075952762891863399087980447128967347281 : Int) * 2 * (15315351901980747749323032819703041012500000 : Int) = (14794075952762891863399087980447128967347281 : Int) * 30630703803961495498646065639406082025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS004G011082E2LogArgument / pow2z (-1 : Int)) = N3.frac (14794075952762891863399087980447128967347281) (15315351901980747749323032819703041012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hBridge24 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge25 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := rfl
  have hBridge31 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge24 hBridge25).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
  have hBridge32 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge33 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt34 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := rfl
  have hBridge39 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge33).trans (N3.div hInt34 hInt37 hInt35 hInt36 hInt38)
  have hInt40 : 0 < (15315351901980747749323032819703041012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15315351901980747749323032819703041012499999 rfl
  have hInt41 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt42 : (14794075952762891863399087980447128967347281 : Int) * 3 ≤ (4 : Int) * 15315351901980747749323032819703041012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16879179749634315407094867337470777147958157 rfl
  have hBridge43 : (q11EdgeS004G011082E2LogArgument / pow2z (-1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : 0 < (15315351901980747749323032819703041012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15315351901980747749323032819703041012499999 rfl
  have hInt46 : (2 : Int) * 15315351901980747749323032819703041012500000 ≤ (14794075952762891863399087980447128967347281 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13751524054327180091551198301935304877041843 rfl
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G011082E2LogArgument / pow2z (-1 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (143 : Int) - 144 = -1 := rfl
  have he : (Nat.log2 q11EdgeS004G011082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G011082E2LogArgument.den : Int) = -1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 14794075952762891863399087980447128967347281 : Int) - (Nat.log2 30630703803961495498646065639406082025000000 : Int)) = -1
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS004G011082E2LogArgument (-1) he hBridge43 hBridge47
theorem q11EdgeS004G011082E2LogDown_exact : rdn (q11EdgeS004G011082E2LogArgument / pow2z q11EdgeS004G011082E2LogK) = q11EdgeS004G011082E2LogDown := by
  have hInt1 : (-1 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt2 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge3 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge3]
  have hBridge6 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge5
  have hBridge7 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS004G011082E2LogK = pow2z (-1 : Int) := by simp only [q11EdgeS004G011082E2LogK]
  have hBridge9 : pow2z q11EdgeS004G011082E2LogK = N3.frac (1) (2) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS004G011082E2LogArgument = N3.frac (14794075952762891863399087980447128967347281) (30630703803961495498646065639406082025000000) := rfl
  have hInt11 : (30630703803961495498646065639406082025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15315351901980747749323032819703041012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (14794075952762891863399087980447128967347281 : Int) * 2 * (15315351901980747749323032819703041012500000 : Int) = (14794075952762891863399087980447128967347281 : Int) * 30630703803961495498646065639406082025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS004G011082E2LogArgument / pow2z q11EdgeS004G011082E2LogK) = N3.frac (14794075952762891863399087980447128967347281) (15315351901980747749323032819703041012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (15315351901980747749323032819703041012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (1062088461066 : Int) * 15315351901980747749323032819703041012500000 ≤ (14794075952762891863399087980447128967347281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5136863056553990909045759107403415672677056 rfl
  have hInt19 : (14794075952762891863399087980447128967347281 : Int) * 1099511627776 < ((1062088461066 : Int)+1) * 15315351901980747749323032819703041012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10178488845426756840277273712299625339822943 rfl
  have hBridge20 : (rdn (q11EdgeS004G011082E2LogArgument / pow2z q11EdgeS004G011082E2LogK)) = N3.frac (1062088461066) 1099511627776 := root129_rdn_cert (1062088461066 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS004G011082E2LogDown = N3.frac (531044230533) (549755813888) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1062088461066 : Int) * 549755813888 = (531044230533 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS004G011082E2LogArgument / pow2z q11EdgeS004G011082E2LogK)) = q11EdgeS004G011082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS004G011082E2LogUp_exact : rup (q11EdgeS004G011082E2LogArgument / pow2z q11EdgeS004G011082E2LogK) = q11EdgeS004G011082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (2 : Int) := rfl
  have hBridge8 : ((1 : Rat) / (2 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-1 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-(-1 : Int)).toNat = 1 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 1 = 2 := rfl
  have hBridge12 : (2 : Rat) ^ 1 = 2 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-1 : Int) = ((1 : Rat) / (2 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS004G011082E2LogK = pow2z (-1 : Int) := by simp only [q11EdgeS004G011082E2LogK]
  have hBridge16 : pow2z q11EdgeS004G011082E2LogK = N3.frac (1) (2) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS004G011082E2LogArgument = N3.frac (14794075952762891863399087980447128967347281) (30630703803961495498646065639406082025000000) := rfl
  have hInt18 : (30630703803961495498646065639406082025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15315351901980747749323032819703041012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14794075952762891863399087980447128967347281 : Int) * 2 * (15315351901980747749323032819703041012500000 : Int) = (14794075952762891863399087980447128967347281 : Int) * 30630703803961495498646065639406082025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS004G011082E2LogArgument / pow2z q11EdgeS004G011082E2LogK) = N3.frac (14794075952762891863399087980447128967347281) (15315351901980747749323032819703041012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (15315351901980747749323032819703041012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((1062088461067 : Int)-1) * 15315351901980747749323032819703041012500000 < (14794075952762891863399087980447128967347281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5136863056553990909045759107403415672677055 rfl
  have hInt26 : (14794075952762891863399087980447128967347281 : Int) * 1099511627776 ≤ (1062088461067 : Int) * 15315351901980747749323032819703041012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10178488845426756840277273712299625339822944 rfl
  have hBridge27 : (rup (q11EdgeS004G011082E2LogArgument / pow2z q11EdgeS004G011082E2LogK)) = N3.frac (1062088461067) 1099511627776 := root129_rup_cert (1062088461067 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS004G011082E2LogUp = N3.frac (1062088461067) (1099511627776) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1062088461067 : Int) * 1099511627776 = (1062088461067 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS004G011082E2LogArgument / pow2z q11EdgeS004G011082E2LogK)) = q11EdgeS004G011082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS004G011082E2LogY_exact : logCoordinate q11EdgeS004G011082E2LogDown = q11EdgeS004G011082E2LogY := by
  have hBridge1 : q11EdgeS004G011082E2LogDown = N3.frac (531044230533) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((531044230533 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-18711583355 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G011082E2LogDown - (1 : Rat)) = N3.frac (-18711583355) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((531044230533 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1080800044421 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G011082E2LogDown + (1 : Rat)) = N3.frac (1080800044421) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1080800044421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1080800044421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-18711583355 : Int) * 549755813888 * (1080800044421 : Int) = (-18711583355 : Int) * 549755813888 * (1080800044421 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G011082E2LogDown - (1 : Rat)) / (q11EdgeS004G011082E2LogDown + (1 : Rat))) = N3.frac (-18711583355) (1080800044421) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G011082E2LogDown = ((q11EdgeS004G011082E2LogDown - (1 : Rat)) / (q11EdgeS004G011082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G011082E2LogDown = N3.frac (-18711583355) (1080800044421) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G011082E2LogY = N3.frac (-18711583355) (1080800044421) := rfl
  have hInt23 : (1080800044421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1080800044421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-18711583355 : Int) * 1080800044421 = (-18711583355 : Int) * 1080800044421 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G011082E2LogDown = q11EdgeS004G011082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G011082E2LogH0 : Rat := ((1507405755919911737755270466907036645077074972145242525037166453078625762803410092066613704593726904860059335650245544327068 : Rat) / 1507255138917361467374864212249793656480274541293012667493000991034334515825292986047700896517842814832649702957454596545293)
def q11EdgeS004G011082E2LogH1 : Rat := ((430182682303222956079760223141933667432682873813598859997230645593226969394898507722344298813369831 : Rat) / 1290315949295329313180549268480647504500772398039585407507019423964120180331021063631012975841674773)
def q11EdgeS004G011082E2LogH2 : Rat := ((1104837353488078945388988445533527543284660711034289852475645899408031416928 : Rat) / 5523004055576782602240258549677401879497858052565897736136397755482710285265)
def q11EdgeS004G011082E2LogH3 : Rat := ((135119449535106701501117615176096414225031364520319 : Rat) / 945615647534273416453245596267330757484915219100133)
def q11EdgeS004G011082E2LogH4 : Rat := ((12852567206389651322981876 : Rat) / 115644744866023121749298859)
def q11EdgeS004G011082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G011082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G011082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G011082E2LogP1 : Rat := ((350123351651113056025 : Rat) / 1168128736020435573225241)
def q11EdgeS004G011082E2LogP2 : Rat := ((122586361371408971534595691276214788800625 : Rat) / 1364524743916700456642490037903796186846919508081)
def q11EdgeS004G011082E2LogP3 : Rat := ((42920347710072245084679361375782623010285739424649888180015625 : Rat) / 1593940564380023839030377647814545996969078803049321135970100362332672521)
def q11EdgeS004G011082E2LogP4 : Rat := ((15027415994281669664301966936047346108562122649188863656622975765923873926000390625 : Rat) / 1861927776760936959856492450910025259019873590244711987744616773396998817216480611300163024302561)
def q11EdgeS004G011082E2LogP5 : Rat := ((5261449254573441772936151599303289054334873432443777472013179621617900332052991402398913420187509765625 : Rat) / 2174971340429093026514955573232025478326514489600306879499279929342474048809946588813421207096454278257791779159386142201)
def q11EdgeS004G011082E2LogP6 : Rat := ((1842156247553503812409558387570928634050402759329999201929612499083321598351290299428982499693929000643524021405625244140625 : Rat) / 2540646522776108920779468840412408009311141776893047675813125438983465982037975494008222878350974198211358108692756751636045180209776210228495441)
theorem q11EdgeS004G011082E2LogH6_exact : hsum (q11EdgeS004G011082E2LogY ^ 2) 6 0 = q11EdgeS004G011082E2LogH6 := by
  have hBridge1 : q11EdgeS004G011082E2LogY = N3.frac (-18711583355) (1080800044421) := rfl
  have hInt2 : (1080800044421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1080800044421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1168128736020435573225241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-18711583355 : Int) * (-18711583355 : Int) * (1168128736020435573225241 : Int) = (350123351651113056025 : Int) * 1080800044421 * 1080800044421 := rfl
  have hBridge6 : (q11EdgeS004G011082E2LogY * q11EdgeS004G011082E2LogY) = N3.frac (350123351651113056025) (1168128736020435573225241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082E2LogY ^ 2) = (q11EdgeS004G011082E2LogY * q11EdgeS004G011082E2LogY) := pow_two q11EdgeS004G011082E2LogY
  have hBridge8 : (q11EdgeS004G011082E2LogY ^ 2) = N3.frac (350123351651113056025) (1168128736020435573225241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G011082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G011082E2LogH5_exact : hsum (q11EdgeS004G011082E2LogY ^ 2) 5 1 = q11EdgeS004G011082E2LogH5 := by
  have hBridge1 : q11EdgeS004G011082E2LogY = N3.frac (-18711583355) (1080800044421) := rfl
  have hInt2 : (1080800044421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1080800044421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1168128736020435573225241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-18711583355 : Int) * (-18711583355 : Int) * (1168128736020435573225241 : Int) = (350123351651113056025 : Int) * 1080800044421 * 1080800044421 := rfl
  have hBridge6 : (q11EdgeS004G011082E2LogY * q11EdgeS004G011082E2LogY) = N3.frac (350123351651113056025) (1168128736020435573225241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082E2LogY ^ 2) = (q11EdgeS004G011082E2LogY * q11EdgeS004G011082E2LogY) := pow_two q11EdgeS004G011082E2LogY
  have hBridge8 : (q11EdgeS004G011082E2LogY ^ 2) = N3.frac (350123351651113056025) (1168128736020435573225241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G011082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1168128736020435573225241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (350123351651113056025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1168128736020435573225241 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G011082E2LogY ^ 2) * q11EdgeS004G011082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G011082E2LogY ^ 2) * q11EdgeS004G011082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G011082E2LogY ^ 2) * q11EdgeS004G011082E2LogH6)) = q11EdgeS004G011082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G011082E2LogY ^ 2) 5 0 q11EdgeS004G011082E2LogH6 q11EdgeS004G011082E2LogH5 q11EdgeS004G011082E2LogH6_exact hBridge32
theorem q11EdgeS004G011082E2LogH4_exact : hsum (q11EdgeS004G011082E2LogY ^ 2) 4 2 = q11EdgeS004G011082E2LogH4 := by
  have hBridge1 : q11EdgeS004G011082E2LogY = N3.frac (-18711583355) (1080800044421) := rfl
  have hInt2 : (1080800044421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1080800044421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1168128736020435573225241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-18711583355 : Int) * (-18711583355 : Int) * (1168128736020435573225241 : Int) = (350123351651113056025 : Int) * 1080800044421 * 1080800044421 := rfl
  have hBridge6 : (q11EdgeS004G011082E2LogY * q11EdgeS004G011082E2LogY) = N3.frac (350123351651113056025) (1168128736020435573225241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082E2LogY ^ 2) = (q11EdgeS004G011082E2LogY * q11EdgeS004G011082E2LogY) := pow_two q11EdgeS004G011082E2LogY
  have hBridge8 : (q11EdgeS004G011082E2LogY ^ 2) = N3.frac (350123351651113056025) (1168128736020435573225241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082E2LogH4 = N3.frac (12852567206389651322981876) (115644744866023121749298859) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G011082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1168128736020435573225241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12849416096224791305477651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (350123351651113056025 : Int) * (1 : Int) * (12849416096224791305477651 : Int) = (350123351651113056025 : Int) * 1168128736020435573225241 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G011082E2LogY ^ 2) * q11EdgeS004G011082E2LogH5) = N3.frac (350123351651113056025) (12849416096224791305477651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12849416096224791305477651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (115644744866023121749298859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12849416096224791305477651 + (350123351651113056025 : Int) * 9) * (115644744866023121749298859 : Int) = (12852567206389651322981876 : Int) * 9 * 12849416096224791305477651 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G011082E2LogY ^ 2) * q11EdgeS004G011082E2LogH5)) = N3.frac (12852567206389651322981876) (115644744866023121749298859) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (115644744866023121749298859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (115644744866023121749298859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12852567206389651322981876 : Int) * 115644744866023121749298859 = (12852567206389651322981876 : Int) * 115644744866023121749298859 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G011082E2LogY ^ 2) * q11EdgeS004G011082E2LogH5)) = q11EdgeS004G011082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G011082E2LogY ^ 2) 4 1 q11EdgeS004G011082E2LogH5 q11EdgeS004G011082E2LogH4 q11EdgeS004G011082E2LogH5_exact hBridge32
theorem q11EdgeS004G011082E2LogH3_exact : hsum (q11EdgeS004G011082E2LogY ^ 2) 3 3 = q11EdgeS004G011082E2LogH3 := by
  have hBridge1 : q11EdgeS004G011082E2LogY = N3.frac (-18711583355) (1080800044421) := rfl
  have hInt2 : (1080800044421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1080800044421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1168128736020435573225241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-18711583355 : Int) * (-18711583355 : Int) * (1168128736020435573225241 : Int) = (350123351651113056025 : Int) * 1080800044421 * 1080800044421 := rfl
  have hBridge6 : (q11EdgeS004G011082E2LogY * q11EdgeS004G011082E2LogY) = N3.frac (350123351651113056025) (1168128736020435573225241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082E2LogY ^ 2) = (q11EdgeS004G011082E2LogY * q11EdgeS004G011082E2LogY) := pow_two q11EdgeS004G011082E2LogY
  have hBridge8 : (q11EdgeS004G011082E2LogY ^ 2) = N3.frac (350123351651113056025) (1168128736020435573225241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082E2LogH3 = N3.frac (135119449535106701501117615176096414225031364520319) (945615647534273416453245596267330757484915219100133) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G011082E2LogH4 = N3.frac (12852567206389651322981876) (115644744866023121749298859) := rfl
  have hInt19 : (1168128736020435573225241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (115644744866023121749298859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (135087949647753345207606513752475822497845031300019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (350123351651113056025 : Int) * (12852567206389651322981876 : Int) * (135087949647753345207606513752475822497845031300019 : Int) = (4499983907622327644443060517227389598047602900 : Int) * 1168128736020435573225241 * 115644744866023121749298859 := rfl
  have hBridge23 : ((q11EdgeS004G011082E2LogY ^ 2) * q11EdgeS004G011082E2LogH4) = N3.frac (4499983907622327644443060517227389598047602900) (135087949647753345207606513752475822497845031300019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (135087949647753345207606513752475822497845031300019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (945615647534273416453245596267330757484915219100133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 135087949647753345207606513752475822497845031300019 + (4499983907622327644443060517227389598047602900 : Int) * 7) * (945615647534273416453245596267330757484915219100133 : Int) = (135119449535106701501117615176096414225031364520319 : Int) * 7 * 135087949647753345207606513752475822497845031300019 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G011082E2LogY ^ 2) * q11EdgeS004G011082E2LogH4)) = N3.frac (135119449535106701501117615176096414225031364520319) (945615647534273416453245596267330757484915219100133) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (945615647534273416453245596267330757484915219100133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (945615647534273416453245596267330757484915219100133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (135119449535106701501117615176096414225031364520319 : Int) * 945615647534273416453245596267330757484915219100133 = (135119449535106701501117615176096414225031364520319 : Int) * 945615647534273416453245596267330757484915219100133 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G011082E2LogY ^ 2) * q11EdgeS004G011082E2LogH4)) = q11EdgeS004G011082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G011082E2LogY ^ 2) 3 2 q11EdgeS004G011082E2LogH4 q11EdgeS004G011082E2LogH3 q11EdgeS004G011082E2LogH4_exact hBridge32
theorem q11EdgeS004G011082E2LogH2_exact : hsum (q11EdgeS004G011082E2LogY ^ 2) 2 4 = q11EdgeS004G011082E2LogH2 := by
  have hBridge1 : q11EdgeS004G011082E2LogY = N3.frac (-18711583355) (1080800044421) := rfl
  have hInt2 : (1080800044421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1080800044421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1168128736020435573225241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-18711583355 : Int) * (-18711583355 : Int) * (1168128736020435573225241 : Int) = (350123351651113056025 : Int) * 1080800044421 * 1080800044421 := rfl
  have hBridge6 : (q11EdgeS004G011082E2LogY * q11EdgeS004G011082E2LogY) = N3.frac (350123351651113056025) (1168128736020435573225241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082E2LogY ^ 2) = (q11EdgeS004G011082E2LogY * q11EdgeS004G011082E2LogY) := pow_two q11EdgeS004G011082E2LogY
  have hBridge8 : (q11EdgeS004G011082E2LogY ^ 2) = N3.frac (350123351651113056025) (1168128736020435573225241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082E2LogH2 = N3.frac (1104837353488078945388988445533527543284660711034289852475645899408031416928) (5523004055576782602240258549677401879497858052565897736136397755482710285265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G011082E2LogH3 = N3.frac (135119449535106701501117615176096414225031364520319) (945615647534273416453245596267330757484915219100133) := rfl
  have hInt19 : (1168128736020435573225241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (945615647534273416453245596267330757484915219100133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1104600811115356520448051709935480375899571610513179547227279551096542057053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (350123351651113056025 : Int) * (135119449535106701501117615176096414225031364520319 : Int) * (1104600811115356520448051709935480375899571610513179547227279551096542057053 : Int) = (47308474544484988187347119609433477017820104222061049673269662297871975 : Int) * 1168128736020435573225241 * 945615647534273416453245596267330757484915219100133 := rfl
  have hBridge23 : ((q11EdgeS004G011082E2LogY ^ 2) * q11EdgeS004G011082E2LogH3) = N3.frac (47308474544484988187347119609433477017820104222061049673269662297871975) (1104600811115356520448051709935480375899571610513179547227279551096542057053) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1104600811115356520448051709935480375899571610513179547227279551096542057053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5523004055576782602240258549677401879497858052565897736136397755482710285265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1104600811115356520448051709935480375899571610513179547227279551096542057053 + (47308474544484988187347119609433477017820104222061049673269662297871975 : Int) * 5) * (5523004055576782602240258549677401879497858052565897736136397755482710285265 : Int) = (1104837353488078945388988445533527543284660711034289852475645899408031416928 : Int) * 5 * 1104600811115356520448051709935480375899571610513179547227279551096542057053 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G011082E2LogY ^ 2) * q11EdgeS004G011082E2LogH3)) = N3.frac (1104837353488078945388988445533527543284660711034289852475645899408031416928) (5523004055576782602240258549677401879497858052565897736136397755482710285265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5523004055576782602240258549677401879497858052565897736136397755482710285265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5523004055576782602240258549677401879497858052565897736136397755482710285265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1104837353488078945388988445533527543284660711034289852475645899408031416928 : Int) * 5523004055576782602240258549677401879497858052565897736136397755482710285265 = (1104837353488078945388988445533527543284660711034289852475645899408031416928 : Int) * 5523004055576782602240258549677401879497858052565897736136397755482710285265 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G011082E2LogY ^ 2) * q11EdgeS004G011082E2LogH3)) = q11EdgeS004G011082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G011082E2LogY ^ 2) 2 3 q11EdgeS004G011082E2LogH3 q11EdgeS004G011082E2LogH2 q11EdgeS004G011082E2LogH3_exact hBridge32
theorem q11EdgeS004G011082E2LogH1_exact : hsum (q11EdgeS004G011082E2LogY ^ 2) 1 5 = q11EdgeS004G011082E2LogH1 := by
  have hBridge1 : q11EdgeS004G011082E2LogY = N3.frac (-18711583355) (1080800044421) := rfl
  have hInt2 : (1080800044421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1080800044421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1168128736020435573225241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-18711583355 : Int) * (-18711583355 : Int) * (1168128736020435573225241 : Int) = (350123351651113056025 : Int) * 1080800044421 * 1080800044421 := rfl
  have hBridge6 : (q11EdgeS004G011082E2LogY * q11EdgeS004G011082E2LogY) = N3.frac (350123351651113056025) (1168128736020435573225241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082E2LogY ^ 2) = (q11EdgeS004G011082E2LogY * q11EdgeS004G011082E2LogY) := pow_two q11EdgeS004G011082E2LogY
  have hBridge8 : (q11EdgeS004G011082E2LogY ^ 2) = N3.frac (350123351651113056025) (1168128736020435573225241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082E2LogH1 = N3.frac (430182682303222956079760223141933667432682873813598859997230645593226969394898507722344298813369831) (1290315949295329313180549268480647504500772398039585407507019423964120180331021063631012975841674773) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G011082E2LogH2 = N3.frac (1104837353488078945388988445533527543284660711034289852475645899408031416928) (5523004055576782602240258549677401879497858052565897736136397755482710285265) := rfl
  have hInt19 : (1168128736020435573225241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5523004055576782602240258549677401879497858052565897736136397755482710285265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1290315949295329313180549268480647504500772398039585407507019423964120180331021063631012975841674773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (350123351651113056025 : Int) * (1104837353488078945388988445533527543284660711034289852475645899408031416928 : Int) * (1290315949295329313180549268480647504500772398039585407507019423964120180331021063631012975841674773 : Int) = (77365871446518352910466981717832599092074467070390828224170938520242617891486512006640199478240 : Int) * 1168128736020435573225241 * 5523004055576782602240258549677401879497858052565897736136397755482710285265 := rfl
  have hBridge23 : ((q11EdgeS004G011082E2LogY ^ 2) * q11EdgeS004G011082E2LogH2) = N3.frac (77365871446518352910466981717832599092074467070390828224170938520242617891486512006640199478240) (1290315949295329313180549268480647504500772398039585407507019423964120180331021063631012975841674773) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1290315949295329313180549268480647504500772398039585407507019423964120180331021063631012975841674773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1290315949295329313180549268480647504500772398039585407507019423964120180331021063631012975841674773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1290315949295329313180549268480647504500772398039585407507019423964120180331021063631012975841674773 + (77365871446518352910466981717832599092074467070390828224170938520242617891486512006640199478240 : Int) * 3) * (1290315949295329313180549268480647504500772398039585407507019423964120180331021063631012975841674773 : Int) = (430182682303222956079760223141933667432682873813598859997230645593226969394898507722344298813369831 : Int) * 3 * 1290315949295329313180549268480647504500772398039585407507019423964120180331021063631012975841674773 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G011082E2LogY ^ 2) * q11EdgeS004G011082E2LogH2)) = N3.frac (430182682303222956079760223141933667432682873813598859997230645593226969394898507722344298813369831) (1290315949295329313180549268480647504500772398039585407507019423964120180331021063631012975841674773) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1290315949295329313180549268480647504500772398039585407507019423964120180331021063631012975841674773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1290315949295329313180549268480647504500772398039585407507019423964120180331021063631012975841674773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (430182682303222956079760223141933667432682873813598859997230645593226969394898507722344298813369831 : Int) * 1290315949295329313180549268480647504500772398039585407507019423964120180331021063631012975841674773 = (430182682303222956079760223141933667432682873813598859997230645593226969394898507722344298813369831 : Int) * 1290315949295329313180549268480647504500772398039585407507019423964120180331021063631012975841674773 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G011082E2LogY ^ 2) * q11EdgeS004G011082E2LogH2)) = q11EdgeS004G011082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G011082E2LogY ^ 2) 1 4 q11EdgeS004G011082E2LogH2 q11EdgeS004G011082E2LogH1 q11EdgeS004G011082E2LogH2_exact hBridge32
theorem q11EdgeS004G011082E2LogH0_exact : hsum (q11EdgeS004G011082E2LogY ^ 2) 0 6 = q11EdgeS004G011082E2LogH0 := by
  have hBridge1 : q11EdgeS004G011082E2LogY = N3.frac (-18711583355) (1080800044421) := rfl
  have hInt2 : (1080800044421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1080800044421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1168128736020435573225241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-18711583355 : Int) * (-18711583355 : Int) * (1168128736020435573225241 : Int) = (350123351651113056025 : Int) * 1080800044421 * 1080800044421 := rfl
  have hBridge6 : (q11EdgeS004G011082E2LogY * q11EdgeS004G011082E2LogY) = N3.frac (350123351651113056025) (1168128736020435573225241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082E2LogY ^ 2) = (q11EdgeS004G011082E2LogY * q11EdgeS004G011082E2LogY) := pow_two q11EdgeS004G011082E2LogY
  have hBridge8 : (q11EdgeS004G011082E2LogY ^ 2) = N3.frac (350123351651113056025) (1168128736020435573225241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082E2LogH0 = N3.frac (1507405755919911737755270466907036645077074972145242525037166453078625762803410092066613704593726904860059335650245544327068) (1507255138917361467374864212249793656480274541293012667493000991034334515825292986047700896517842814832649702957454596545293) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G011082E2LogH1 = N3.frac (430182682303222956079760223141933667432682873813598859997230645593226969394898507722344298813369831) (1290315949295329313180549268480647504500772398039585407507019423964120180331021063631012975841674773) := rfl
  have hInt19 : (1168128736020435573225241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1290315949295329313180549268480647504500772398039585407507019423964120180331021063631012975841674773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1507255138917361467374864212249793656480274541293012667493000991034334515825292986047700896517842814832649702957454596545293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (350123351651113056025 : Int) * (430182682303222956079760223141933667432682873813598859997230645593226969394898507722344298813369831 : Int) * (1507255138917361467374864212249793656480274541293012667493000991034334515825292986047700896517842814832649702957454596545293 : Int) = (150617002550270380406254657242988596800430852229857544165462044291246978117106018912808075884090027409632692790947781775 : Int) * 1168128736020435573225241 * 1290315949295329313180549268480647504500772398039585407507019423964120180331021063631012975841674773 := rfl
  have hBridge23 : ((q11EdgeS004G011082E2LogY ^ 2) * q11EdgeS004G011082E2LogH1) = N3.frac (150617002550270380406254657242988596800430852229857544165462044291246978117106018912808075884090027409632692790947781775) (1507255138917361467374864212249793656480274541293012667493000991034334515825292986047700896517842814832649702957454596545293) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1507255138917361467374864212249793656480274541293012667493000991034334515825292986047700896517842814832649702957454596545293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1507255138917361467374864212249793656480274541293012667493000991034334515825292986047700896517842814832649702957454596545293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1507255138917361467374864212249793656480274541293012667493000991034334515825292986047700896517842814832649702957454596545293 + (150617002550270380406254657242988596800430852229857544165462044291246978117106018912808075884090027409632692790947781775 : Int) * 1) * (1507255138917361467374864212249793656480274541293012667493000991034334515825292986047700896517842814832649702957454596545293 : Int) = (1507405755919911737755270466907036645077074972145242525037166453078625762803410092066613704593726904860059335650245544327068 : Int) * 1 * 1507255138917361467374864212249793656480274541293012667493000991034334515825292986047700896517842814832649702957454596545293 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G011082E2LogY ^ 2) * q11EdgeS004G011082E2LogH1)) = N3.frac (1507405755919911737755270466907036645077074972145242525037166453078625762803410092066613704593726904860059335650245544327068) (1507255138917361467374864212249793656480274541293012667493000991034334515825292986047700896517842814832649702957454596545293) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1507255138917361467374864212249793656480274541293012667493000991034334515825292986047700896517842814832649702957454596545293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1507255138917361467374864212249793656480274541293012667493000991034334515825292986047700896517842814832649702957454596545293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1507405755919911737755270466907036645077074972145242525037166453078625762803410092066613704593726904860059335650245544327068 : Int) * 1507255138917361467374864212249793656480274541293012667493000991034334515825292986047700896517842814832649702957454596545293 = (1507405755919911737755270466907036645077074972145242525037166453078625762803410092066613704593726904860059335650245544327068 : Int) * 1507255138917361467374864212249793656480274541293012667493000991034334515825292986047700896517842814832649702957454596545293 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G011082E2LogY ^ 2) * q11EdgeS004G011082E2LogH1)) = q11EdgeS004G011082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G011082E2LogY ^ 2) 0 5 q11EdgeS004G011082E2LogH1 q11EdgeS004G011082E2LogH0 q11EdgeS004G011082E2LogH1_exact hBridge32
theorem q11EdgeS004G011082E2LogP0_exact : (q11EdgeS004G011082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G011082E2LogP0 := by
  have hBridge1 : q11EdgeS004G011082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G011082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G011082E2LogP1_exact : (q11EdgeS004G011082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G011082E2LogP1 := by
  have hBridge1 : q11EdgeS004G011082E2LogP1 = N3.frac (350123351651113056025) (1168128736020435573225241) := rfl
  have hBridge2 : q11EdgeS004G011082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G011082E2LogY = N3.frac (-18711583355) (1080800044421) := rfl
  have hInt4 : (1080800044421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1080800044421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1168128736020435573225241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-18711583355 : Int) * (-18711583355 : Int) * (1168128736020435573225241 : Int) = (350123351651113056025 : Int) * 1080800044421 * 1080800044421 := rfl
  have hBridge8 : (q11EdgeS004G011082E2LogY * q11EdgeS004G011082E2LogY) = N3.frac (350123351651113056025) (1168128736020435573225241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082E2LogY ^ 2) = (q11EdgeS004G011082E2LogY * q11EdgeS004G011082E2LogY) := pow_two q11EdgeS004G011082E2LogY
  have hBridge10 : (q11EdgeS004G011082E2LogY ^ 2) = N3.frac (350123351651113056025) (1168128736020435573225241) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1168128736020435573225241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1168128736020435573225241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (350123351651113056025 : Int) * (1168128736020435573225241 : Int) = (350123351651113056025 : Int) * 1 * 1168128736020435573225241 := rfl
  have hBridge15 : (q11EdgeS004G011082E2LogP0 * (q11EdgeS004G011082E2LogY ^ 2)) = N3.frac (350123351651113056025) (1168128736020435573225241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1168128736020435573225241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1168128736020435573225241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (350123351651113056025 : Int) * 1168128736020435573225241 = (350123351651113056025 : Int) * 1168128736020435573225241 := rfl
  have hBridge19 : (q11EdgeS004G011082E2LogP0 * (q11EdgeS004G011082E2LogY ^ 2)) = q11EdgeS004G011082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082E2LogY ^ 2) 0 q11EdgeS004G011082E2LogP0 q11EdgeS004G011082E2LogP1 q11EdgeS004G011082E2LogP0_exact hBridge19
theorem q11EdgeS004G011082E2LogP2_exact : (q11EdgeS004G011082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G011082E2LogP2 := by
  have hBridge1 : q11EdgeS004G011082E2LogP2 = N3.frac (122586361371408971534595691276214788800625) (1364524743916700456642490037903796186846919508081) := rfl
  have hBridge2 : q11EdgeS004G011082E2LogP1 = N3.frac (350123351651113056025) (1168128736020435573225241) := rfl
  have hBridge3 : q11EdgeS004G011082E2LogY = N3.frac (-18711583355) (1080800044421) := rfl
  have hInt4 : (1080800044421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1080800044421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1168128736020435573225241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-18711583355 : Int) * (-18711583355 : Int) * (1168128736020435573225241 : Int) = (350123351651113056025 : Int) * 1080800044421 * 1080800044421 := rfl
  have hBridge8 : (q11EdgeS004G011082E2LogY * q11EdgeS004G011082E2LogY) = N3.frac (350123351651113056025) (1168128736020435573225241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082E2LogY ^ 2) = (q11EdgeS004G011082E2LogY * q11EdgeS004G011082E2LogY) := pow_two q11EdgeS004G011082E2LogY
  have hBridge10 : (q11EdgeS004G011082E2LogY ^ 2) = N3.frac (350123351651113056025) (1168128736020435573225241) := hBridge9.trans hBridge8
  have hInt11 : (1168128736020435573225241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1168128736020435573225241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1364524743916700456642490037903796186846919508081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (350123351651113056025 : Int) * (350123351651113056025 : Int) * (1364524743916700456642490037903796186846919508081 : Int) = (122586361371408971534595691276214788800625 : Int) * 1168128736020435573225241 * 1168128736020435573225241 := rfl
  have hBridge15 : (q11EdgeS004G011082E2LogP1 * (q11EdgeS004G011082E2LogY ^ 2)) = N3.frac (122586361371408971534595691276214788800625) (1364524743916700456642490037903796186846919508081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1364524743916700456642490037903796186846919508081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1364524743916700456642490037903796186846919508081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (122586361371408971534595691276214788800625 : Int) * 1364524743916700456642490037903796186846919508081 = (122586361371408971534595691276214788800625 : Int) * 1364524743916700456642490037903796186846919508081 := rfl
  have hBridge19 : (q11EdgeS004G011082E2LogP1 * (q11EdgeS004G011082E2LogY ^ 2)) = q11EdgeS004G011082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082E2LogY ^ 2) 1 q11EdgeS004G011082E2LogP1 q11EdgeS004G011082E2LogP2 q11EdgeS004G011082E2LogP1_exact hBridge19
theorem q11EdgeS004G011082E2LogP3_exact : (q11EdgeS004G011082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G011082E2LogP3 := by
  have hBridge1 : q11EdgeS004G011082E2LogP3 = N3.frac (42920347710072245084679361375782623010285739424649888180015625) (1593940564380023839030377647814545996969078803049321135970100362332672521) := rfl
  have hBridge2 : q11EdgeS004G011082E2LogP2 = N3.frac (122586361371408971534595691276214788800625) (1364524743916700456642490037903796186846919508081) := rfl
  have hBridge3 : q11EdgeS004G011082E2LogY = N3.frac (-18711583355) (1080800044421) := rfl
  have hInt4 : (1080800044421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1080800044421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1168128736020435573225241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-18711583355 : Int) * (-18711583355 : Int) * (1168128736020435573225241 : Int) = (350123351651113056025 : Int) * 1080800044421 * 1080800044421 := rfl
  have hBridge8 : (q11EdgeS004G011082E2LogY * q11EdgeS004G011082E2LogY) = N3.frac (350123351651113056025) (1168128736020435573225241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082E2LogY ^ 2) = (q11EdgeS004G011082E2LogY * q11EdgeS004G011082E2LogY) := pow_two q11EdgeS004G011082E2LogY
  have hBridge10 : (q11EdgeS004G011082E2LogY ^ 2) = N3.frac (350123351651113056025) (1168128736020435573225241) := hBridge9.trans hBridge8
  have hInt11 : (1364524743916700456642490037903796186846919508081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1168128736020435573225241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1593940564380023839030377647814545996969078803049321135970100362332672521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (122586361371408971534595691276214788800625 : Int) * (350123351651113056025 : Int) * (1593940564380023839030377647814545996969078803049321135970100362332672521 : Int) = (42920347710072245084679361375782623010285739424649888180015625 : Int) * 1364524743916700456642490037903796186846919508081 * 1168128736020435573225241 := rfl
  have hBridge15 : (q11EdgeS004G011082E2LogP2 * (q11EdgeS004G011082E2LogY ^ 2)) = N3.frac (42920347710072245084679361375782623010285739424649888180015625) (1593940564380023839030377647814545996969078803049321135970100362332672521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1593940564380023839030377647814545996969078803049321135970100362332672521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1593940564380023839030377647814545996969078803049321135970100362332672521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (42920347710072245084679361375782623010285739424649888180015625 : Int) * 1593940564380023839030377647814545996969078803049321135970100362332672521 = (42920347710072245084679361375782623010285739424649888180015625 : Int) * 1593940564380023839030377647814545996969078803049321135970100362332672521 := rfl
  have hBridge19 : (q11EdgeS004G011082E2LogP2 * (q11EdgeS004G011082E2LogY ^ 2)) = q11EdgeS004G011082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082E2LogY ^ 2) 2 q11EdgeS004G011082E2LogP2 q11EdgeS004G011082E2LogP3 q11EdgeS004G011082E2LogP2_exact hBridge19
theorem q11EdgeS004G011082E2LogP4_exact : (q11EdgeS004G011082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G011082E2LogP4 := by
  have hBridge1 : q11EdgeS004G011082E2LogP4 = N3.frac (15027415994281669664301966936047346108562122649188863656622975765923873926000390625) (1861927776760936959856492450910025259019873590244711987744616773396998817216480611300163024302561) := rfl
  have hBridge2 : q11EdgeS004G011082E2LogP3 = N3.frac (42920347710072245084679361375782623010285739424649888180015625) (1593940564380023839030377647814545996969078803049321135970100362332672521) := rfl
  have hBridge3 : q11EdgeS004G011082E2LogY = N3.frac (-18711583355) (1080800044421) := rfl
  have hInt4 : (1080800044421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1080800044421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1168128736020435573225241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-18711583355 : Int) * (-18711583355 : Int) * (1168128736020435573225241 : Int) = (350123351651113056025 : Int) * 1080800044421 * 1080800044421 := rfl
  have hBridge8 : (q11EdgeS004G011082E2LogY * q11EdgeS004G011082E2LogY) = N3.frac (350123351651113056025) (1168128736020435573225241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082E2LogY ^ 2) = (q11EdgeS004G011082E2LogY * q11EdgeS004G011082E2LogY) := pow_two q11EdgeS004G011082E2LogY
  have hBridge10 : (q11EdgeS004G011082E2LogY ^ 2) = N3.frac (350123351651113056025) (1168128736020435573225241) := hBridge9.trans hBridge8
  have hInt11 : (1593940564380023839030377647814545996969078803049321135970100362332672521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1168128736020435573225241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1861927776760936959856492450910025259019873590244711987744616773396998817216480611300163024302561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (42920347710072245084679361375782623010285739424649888180015625 : Int) * (350123351651113056025 : Int) * (1861927776760936959856492450910025259019873590244711987744616773396998817216480611300163024302561 : Int) = (15027415994281669664301966936047346108562122649188863656622975765923873926000390625 : Int) * 1593940564380023839030377647814545996969078803049321135970100362332672521 * 1168128736020435573225241 := rfl
  have hBridge15 : (q11EdgeS004G011082E2LogP3 * (q11EdgeS004G011082E2LogY ^ 2)) = N3.frac (15027415994281669664301966936047346108562122649188863656622975765923873926000390625) (1861927776760936959856492450910025259019873590244711987744616773396998817216480611300163024302561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1861927776760936959856492450910025259019873590244711987744616773396998817216480611300163024302561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1861927776760936959856492450910025259019873590244711987744616773396998817216480611300163024302561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15027415994281669664301966936047346108562122649188863656622975765923873926000390625 : Int) * 1861927776760936959856492450910025259019873590244711987744616773396998817216480611300163024302561 = (15027415994281669664301966936047346108562122649188863656622975765923873926000390625 : Int) * 1861927776760936959856492450910025259019873590244711987744616773396998817216480611300163024302561 := rfl
  have hBridge19 : (q11EdgeS004G011082E2LogP3 * (q11EdgeS004G011082E2LogY ^ 2)) = q11EdgeS004G011082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082E2LogY ^ 2) 3 q11EdgeS004G011082E2LogP3 q11EdgeS004G011082E2LogP4 q11EdgeS004G011082E2LogP3_exact hBridge19
theorem q11EdgeS004G011082E2LogP5_exact : (q11EdgeS004G011082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G011082E2LogP5 := by
  have hBridge1 : q11EdgeS004G011082E2LogP5 = N3.frac (5261449254573441772936151599303289054334873432443777472013179621617900332052991402398913420187509765625) (2174971340429093026514955573232025478326514489600306879499279929342474048809946588813421207096454278257791779159386142201) := rfl
  have hBridge2 : q11EdgeS004G011082E2LogP4 = N3.frac (15027415994281669664301966936047346108562122649188863656622975765923873926000390625) (1861927776760936959856492450910025259019873590244711987744616773396998817216480611300163024302561) := rfl
  have hBridge3 : q11EdgeS004G011082E2LogY = N3.frac (-18711583355) (1080800044421) := rfl
  have hInt4 : (1080800044421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1080800044421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1168128736020435573225241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-18711583355 : Int) * (-18711583355 : Int) * (1168128736020435573225241 : Int) = (350123351651113056025 : Int) * 1080800044421 * 1080800044421 := rfl
  have hBridge8 : (q11EdgeS004G011082E2LogY * q11EdgeS004G011082E2LogY) = N3.frac (350123351651113056025) (1168128736020435573225241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082E2LogY ^ 2) = (q11EdgeS004G011082E2LogY * q11EdgeS004G011082E2LogY) := pow_two q11EdgeS004G011082E2LogY
  have hBridge10 : (q11EdgeS004G011082E2LogY ^ 2) = N3.frac (350123351651113056025) (1168128736020435573225241) := hBridge9.trans hBridge8
  have hInt11 : (1861927776760936959856492450910025259019873590244711987744616773396998817216480611300163024302561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1168128736020435573225241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2174971340429093026514955573232025478326514489600306879499279929342474048809946588813421207096454278257791779159386142201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15027415994281669664301966936047346108562122649188863656622975765923873926000390625 : Int) * (350123351651113056025 : Int) * (2174971340429093026514955573232025478326514489600306879499279929342474048809946588813421207096454278257791779159386142201 : Int) = (5261449254573441772936151599303289054334873432443777472013179621617900332052991402398913420187509765625 : Int) * 1861927776760936959856492450910025259019873590244711987744616773396998817216480611300163024302561 * 1168128736020435573225241 := rfl
  have hBridge15 : (q11EdgeS004G011082E2LogP4 * (q11EdgeS004G011082E2LogY ^ 2)) = N3.frac (5261449254573441772936151599303289054334873432443777472013179621617900332052991402398913420187509765625) (2174971340429093026514955573232025478326514489600306879499279929342474048809946588813421207096454278257791779159386142201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2174971340429093026514955573232025478326514489600306879499279929342474048809946588813421207096454278257791779159386142201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2174971340429093026514955573232025478326514489600306879499279929342474048809946588813421207096454278257791779159386142201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5261449254573441772936151599303289054334873432443777472013179621617900332052991402398913420187509765625 : Int) * 2174971340429093026514955573232025478326514489600306879499279929342474048809946588813421207096454278257791779159386142201 = (5261449254573441772936151599303289054334873432443777472013179621617900332052991402398913420187509765625 : Int) * 2174971340429093026514955573232025478326514489600306879499279929342474048809946588813421207096454278257791779159386142201 := rfl
  have hBridge19 : (q11EdgeS004G011082E2LogP4 * (q11EdgeS004G011082E2LogY ^ 2)) = q11EdgeS004G011082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082E2LogY ^ 2) 4 q11EdgeS004G011082E2LogP4 q11EdgeS004G011082E2LogP5 q11EdgeS004G011082E2LogP4_exact hBridge19
theorem q11EdgeS004G011082E2LogP6_exact : (q11EdgeS004G011082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G011082E2LogP6 := by
  have hBridge1 : q11EdgeS004G011082E2LogP6 = N3.frac (1842156247553503812409558387570928634050402759329999201929612499083321598351290299428982499693929000643524021405625244140625) (2540646522776108920779468840412408009311141776893047675813125438983465982037975494008222878350974198211358108692756751636045180209776210228495441) := rfl
  have hBridge2 : q11EdgeS004G011082E2LogP5 = N3.frac (5261449254573441772936151599303289054334873432443777472013179621617900332052991402398913420187509765625) (2174971340429093026514955573232025478326514489600306879499279929342474048809946588813421207096454278257791779159386142201) := rfl
  have hBridge3 : q11EdgeS004G011082E2LogY = N3.frac (-18711583355) (1080800044421) := rfl
  have hInt4 : (1080800044421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1080800044421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1168128736020435573225241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-18711583355 : Int) * (-18711583355 : Int) * (1168128736020435573225241 : Int) = (350123351651113056025 : Int) * 1080800044421 * 1080800044421 := rfl
  have hBridge8 : (q11EdgeS004G011082E2LogY * q11EdgeS004G011082E2LogY) = N3.frac (350123351651113056025) (1168128736020435573225241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082E2LogY ^ 2) = (q11EdgeS004G011082E2LogY * q11EdgeS004G011082E2LogY) := pow_two q11EdgeS004G011082E2LogY
  have hBridge10 : (q11EdgeS004G011082E2LogY ^ 2) = N3.frac (350123351651113056025) (1168128736020435573225241) := hBridge9.trans hBridge8
  have hInt11 : (2174971340429093026514955573232025478326514489600306879499279929342474048809946588813421207096454278257791779159386142201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1168128736020435573225241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2540646522776108920779468840412408009311141776893047675813125438983465982037975494008222878350974198211358108692756751636045180209776210228495441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5261449254573441772936151599303289054334873432443777472013179621617900332052991402398913420187509765625 : Int) * (350123351651113056025 : Int) * (2540646522776108920779468840412408009311141776893047675813125438983465982037975494008222878350974198211358108692756751636045180209776210228495441 : Int) = (1842156247553503812409558387570928634050402759329999201929612499083321598351290299428982499693929000643524021405625244140625 : Int) * 2174971340429093026514955573232025478326514489600306879499279929342474048809946588813421207096454278257791779159386142201 * 1168128736020435573225241 := rfl
  have hBridge15 : (q11EdgeS004G011082E2LogP5 * (q11EdgeS004G011082E2LogY ^ 2)) = N3.frac (1842156247553503812409558387570928634050402759329999201929612499083321598351290299428982499693929000643524021405625244140625) (2540646522776108920779468840412408009311141776893047675813125438983465982037975494008222878350974198211358108692756751636045180209776210228495441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2540646522776108920779468840412408009311141776893047675813125438983465982037975494008222878350974198211358108692756751636045180209776210228495441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2540646522776108920779468840412408009311141776893047675813125438983465982037975494008222878350974198211358108692756751636045180209776210228495441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1842156247553503812409558387570928634050402759329999201929612499083321598351290299428982499693929000643524021405625244140625 : Int) * 2540646522776108920779468840412408009311141776893047675813125438983465982037975494008222878350974198211358108692756751636045180209776210228495441 = (1842156247553503812409558387570928634050402759329999201929612499083321598351290299428982499693929000643524021405625244140625 : Int) * 2540646522776108920779468840412408009311141776893047675813125438983465982037975494008222878350974198211358108692756751636045180209776210228495441 := rfl
  have hBridge19 : (q11EdgeS004G011082E2LogP5 * (q11EdgeS004G011082E2LogY ^ 2)) = q11EdgeS004G011082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082E2LogY ^ 2) 5 q11EdgeS004G011082E2LogP5 q11EdgeS004G011082E2LogP6 q11EdgeS004G011082E2LogP5_exact hBridge19
def q11EdgeS004G011082E2LogPositive : QI := ⟨((-800198252489 : Rat) / 1099511627776), ((-800198252487 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G011082E2LogPositive_exact : logPos q11EdgeS004G011082E2LogArgument q11EdgeS004G011082E2LogK = q11EdgeS004G011082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G011082E2LogArgument q11EdgeS004G011082E2LogK q11EdgeS004G011082E2LogDown q11EdgeS004G011082E2LogUp q11EdgeS004G011082E2LogY q11EdgeS004G011082E2LogH0 q11EdgeS004G011082E2LogP6 q11EdgeS004G011082E2LogPositive
    q11EdgeS004G011082E2LogDown_exact q11EdgeS004G011082E2LogUp_exact q11EdgeS004G011082E2LogY_exact q11EdgeS004G011082E2LogH0_exact q11EdgeS004G011082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G011082E2LogDown = N3.frac (531044230533) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G011082E2LogUp = N3.frac (1062088461067) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G011082E2LogY = N3.frac (-18711583355) (1080800044421) := rfl
  have hBridge7 : q11EdgeS004G011082E2LogH0 = N3.frac (1507405755919911737755270466907036645077074972145242525037166453078625762803410092066613704593726904860059335650245544327068) (1507255138917361467374864212249793656480274541293012667493000991034334515825292986047700896517842814832649702957454596545293) := rfl
  have hBridge8 : q11EdgeS004G011082E2LogP6 = N3.frac (1842156247553503812409558387570928634050402759329999201929612499083321598351290299428982499693929000643524021405625244140625) (2540646522776108920779468840412408009311141776893047675813125438983465982037975494008222878350974198211358108692756751636045180209776210228495441) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (531044230533 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 531044230532 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G011082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1080800044421 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1080800044420 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-18711583355 : Int) * 1 < (0 : Int) * 1080800044421 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18711583354 rfl
  have hBridge16 : q11EdgeS004G011082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G011082E2LogY) = N3.frac (18711583355) (1080800044421) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-18711583355) (1080800044421))
  have hInt18 : (1080800044421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1507255138917361467374864212249793656480274541293012667493000991034334515825292986047700896517842814832649702957454596545293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1629041421095664799786866982858420156271964738739763489803351173816505767440150186795694862181406038490223476637549383019243307538460353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-18711583355 : Int) * (1507405755919911737755270466907036645077074972145242525037166453078625762803410092066613704593726904860059335650245544327068 : Int) * (1629041421095664799786866982858420156271964738739763489803351173816505767440150186795694862181406038490223476637549383019243307538460353 : Int) = (-28205948451702213185250643932100785220399238740880008673923614559790402329546466415952666546090867390395154869265492628893280264753140 : Int) * 1080800044421 * 1507255138917361467374864212249793656480274541293012667493000991034334515825292986047700896517842814832649702957454596545293 := rfl
  have hBridge22 : (q11EdgeS004G011082E2LogY * q11EdgeS004G011082E2LogH0) = N3.frac (-28205948451702213185250643932100785220399238740880008673923614559790402329546466415952666546090867390395154869265492628893280264753140) (1629041421095664799786866982858420156271964738739763489803351173816505767440150186795694862181406038490223476637549383019243307538460353) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1629041421095664799786866982858420156271964738739763489803351173816505767440150186795694862181406038490223476637549383019243307538460353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1629041421095664799786866982858420156271964738739763489803351173816505767440150186795694862181406038490223476637549383019243307538460353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-28205948451702213185250643932100785220399238740880008673923614559790402329546466415952666546090867390395154869265492628893280264753140 : Int) * (1629041421095664799786866982858420156271964738739763489803351173816505767440150186795694862181406038490223476637549383019243307538460353 : Int) = (-56411896903404426370501287864201570440798477481760017347847229119580804659092932831905333092181734780790309738530985257786560529506280 : Int) * 1 * 1629041421095664799786866982858420156271964738739763489803351173816505767440150186795694862181406038490223476637549383019243307538460353 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G011082E2LogY * q11EdgeS004G011082E2LogH0)) = N3.frac (-56411896903404426370501287864201570440798477481760017347847229119580804659092932831905333092181734780790309738530985257786560529506280) (1629041421095664799786866982858420156271964738739763489803351173816505767440150186795694862181406038490223476637549383019243307538460353) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1080800044421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2540646522776108920779468840412408009311141776893047675813125438983465982037975494008222878350974198211358108692756751636045180209776210228495441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2745930874674477709815984292662515936423058214076234799384896781748175158471186302032996706261001392655460702621870043409185295195489078113426907192795984661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (18711583355 : Int) * (1842156247553503812409558387570928634050402759329999201929612499083321598351290299428982499693929000643524021405625244140625 : Int) * (2745930874674477709815984292662515936423058214076234799384896781748175158471186302032996706261001392655460702621870043409185295195489078113426907192795984661 : Int) = (34469660179031401408211735167772827110790402502525284018989421119447433177821999009568314945859214482993148367476161021629530029296875 : Int) * 1080800044421 * 2540646522776108920779468840412408009311141776893047675813125438983465982037975494008222878350974198211358108692756751636045180209776210228495441 := rfl
  have hBridge32 : ((-q11EdgeS004G011082E2LogY) * q11EdgeS004G011082E2LogP6) = N3.frac (34469660179031401408211735167772827110790402502525284018989421119447433177821999009568314945859214482993148367476161021629530029296875) (2745930874674477709815984292662515936423058214076234799384896781748175158471186302032996706261001392655460702621870043409185295195489078113426907192795984661) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1080800044421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1080800044421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1168128736020435573225241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-18711583355 : Int) * (-18711583355 : Int) * (1168128736020435573225241 : Int) = (350123351651113056025 : Int) * 1080800044421 * 1080800044421 := rfl
  have hBridge37 : (q11EdgeS004G011082E2LogY * q11EdgeS004G011082E2LogY) = N3.frac (350123351651113056025) (1168128736020435573225241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G011082E2LogY ^ 2) = (q11EdgeS004G011082E2LogY * q11EdgeS004G011082E2LogY) := pow_two q11EdgeS004G011082E2LogY
  have hBridge39 : (q11EdgeS004G011082E2LogY ^ 2) = N3.frac (350123351651113056025) (1168128736020435573225241) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1168128736020435573225241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1168128736020435573225241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1168128736020435573225241 - (350123351651113056025 : Int) * 1) * (1168128736020435573225241 : Int) = (1167778612668784460169216 : Int) * 1 * 1168128736020435573225241 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G011082E2LogY ^ 2)) = N3.frac (1167778612668784460169216) (1168128736020435573225241) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2745930874674477709815984292662515936423058214076234799384896781748175158471186302032996706261001392655460702621870043409185295195489078113426907192795984661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1168128736020435573225241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2745107836518153746772181941774351583820534402821494391676283085129072709167467819914426462730077934450386880820958113845881752721659060723055480434260443136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1167778612668784460169216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (34469660179031401408211735167772827110790402502525284018989421119447433177821999009568314945859214482993148367476161021629530029296875 : Int) * 1168128736020435573225241 * (2745107836518153746772181941774351583820534402821494391676283085129072709167467819914426462730077934450386880820958113845881752721659060723055480434260443136 : Int) = (34469660179031401408211735167772827110790402502525284018989421119447433177821999009568314945859214482993148367476161021629530029296875 : Int) * 2745930874674477709815984292662515936423058214076234799384896781748175158471186302032996706261001392655460702621870043409185295195489078113426907192795984661 * (1167778612668784460169216 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G011082E2LogY) * q11EdgeS004G011082E2LogP6) / ((1 : Rat) - (q11EdgeS004G011082E2LogY ^ 2))) = N3.frac (34469660179031401408211735167772827110790402502525284018989421119447433177821999009568314945859214482993148367476161021629530029296875) (2745107836518153746772181941774351583820534402821494391676283085129072709167467819914426462730077934450386880820958113845881752721659060723055480434260443136) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2745107836518153746772181941774351583820534402821494391676283085129072709167467819914426462730077934450386880820958113845881752721659060723055480434260443136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1372553918259076873386090970887175791910267201410747195838141542564536354583733909957213231365038967225193440410479056922940876360829530361527740217130221568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (34469660179031401408211735167772827110790402502525284018989421119447433177821999009568314945859214482993148367476161021629530029296875 : Int) * (1372553918259076873386090970887175791910267201410747195838141542564536354583733909957213231365038967225193440410479056922940876360829530361527740217130221568 : Int) = (34469660179031401408211735167772827110790402502525284018989421119447433177821999009568314945859214482993148367476161021629530029296875 : Int) * 1 * 2745107836518153746772181941774351583820534402821494391676283085129072709167467819914426462730077934450386880820958113845881752721659060723055480434260443136 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G011082E2LogY) * q11EdgeS004G011082E2LogP6) / ((1 : Rat) - (q11EdgeS004G011082E2LogY ^ 2)))) = N3.frac (34469660179031401408211735167772827110790402502525284018989421119447433177821999009568314945859214482993148367476161021629530029296875) (1372553918259076873386090970887175791910267201410747195838141542564536354583733909957213231365038967225193440410479056922940876360829530361527740217130221568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-1 : Rat) = N3.frac (-1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-1 : Int)
  have hBridge61 : (q11EdgeS004G011082E2LogK : Rat) = (-1 : Rat) := by simp only [q11EdgeS004G011082E2LogK, Int.cast_ofNat, Int.cast_neg, Int.cast_one]
  have hBridge62 : (q11EdgeS004G011082E2LogK : Rat) = N3.frac (-1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (-1 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hBridge66 : (q11EdgeS004G011082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1062088461067 : Int) * 549755813888 - (531044230533 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS004G011082E2LogUp - q11EdgeS004G011082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1062088461066 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (531044230533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (1062088461066 : Int) = (1 : Int) * 1099511627776 * (531044230533 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G011082E2LogUp - q11EdgeS004G011082E2LogDown) / q11EdgeS004G011082E2LogDown) = N3.frac (1) (1062088461066) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1629041421095664799786866982858420156271964738739763489803351173816505767440150186795694862181406038490223476637549383019243307538460353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1372553918259076873386090970887175791910267201410747195838141542564536354583733909957213231365038967225193440410479056922940876360829530361527740217130221568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (317059955117846757752187014274937607931271723525882602238610696332407897908842533200116256445324001429019684734820662149199342439351621513512907990157081182208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-56411896903404426370501287864201570440798477481760017347847229119580804659092932831905333092181734780790309738530985257786560529506280 : Int) * 1372553918259076873386090970887175791910267201410747195838141542564536354583733909957213231365038967225193440410479056922940876360829530361527740217130221568 - (34469660179031401408211735167772827110790402502525284018989421119447433177821999009568314945859214482993148367476161021629530029296875 : Int) * 1629041421095664799786866982858420156271964738739763489803351173816505767440150186795694862181406038490223476637549383019243307538460353) * (317059955117846757752187014274937607931271723525882602238610696332407897908842533200116256445324001429019684734820662149199342439351621513512907990157081182208 : Int) = (-10979434450645353186552127272248306514367167035989267698185283687383783085842906368686521658527544044991546402631241309831046595441692590537353448598390024205 : Int) * 1629041421095664799786866982858420156271964738739763489803351173816505767440150186795694862181406038490223476637549383019243307538460353 * 1372553918259076873386090970887175791910267201410747195838141542564536354583733909957213231365038967225193440410479056922940876360829530361527740217130221568 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G011082E2LogY * q11EdgeS004G011082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS004G011082E2LogY) * q11EdgeS004G011082E2LogP6) / ((1 : Rat) - (q11EdgeS004G011082E2LogY ^ 2))))) = N3.frac (-10979434450645353186552127272248306514367167035989267698185283687383783085842906368686521658527544044991546402631241309831046595441692590537353448598390024205) (317059955117846757752187014274937607931271723525882602238610696332407897908842533200116256445324001429019684734820662149199342439351621513512907990157081182208) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (-1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G011082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (317059955117846757752187014274937607931271723525882602238610696332407897908842533200116256445324001429019684734820662149199342439351621513512907990157081182208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (151185967978404406429379946839779666867862569582883168334298465887264203028126970863397720549261093821058122985277491640662833423305330998188451762274304000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-10979434450645353186552127272248306514367167035989267698185283687383783085842906368686521658527544044991546402631241309831046595441692590537353448598390024205 : Int) * 500000000000000000000 + (-346573590279972654709 : Int) * 317059955117846757752187014274937607931271723525882602238610696332407897908842533200116256445324001429019684734820662149199342439351621513512907990157081182208) * (151185967978404406429379946839779666867862569582883168334298465887264203028126970863397720549261093821058122985277491640662833423305330998188451762274304000000000000000000000 : Int) = (-110029529766580407937595172153948546410682352927882750777661542229686043718042175052622446010941855788555763159034506138579023843291118981466789304380058925327783915727235697 : Int) * 317059955117846757752187014274937607931271723525882602238610696332407897908842533200116256445324001429019684734820662149199342439351621513512907990157081182208 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G011082E2LogY * q11EdgeS004G011082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS004G011082E2LogY) * q11EdgeS004G011082E2LogP6) / ((1 : Rat) - (q11EdgeS004G011082E2LogY ^ 2))))) + ((q11EdgeS004G011082E2LogK : Rat) * L2.hi)) = N3.frac (-110029529766580407937595172153948546410682352927882750777661542229686043718042175052622446010941855788555763159034506138579023843291118981466789304380058925327783915727235697) (151185967978404406429379946839779666867862569582883168334298465887264203028126970863397720549261093821058122985277491640662833423305330998188451762274304000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1629041421095664799786866982858420156271964738739763489803351173816505767440150186795694862181406038490223476637549383019243307538460353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1372553918259076873386090970887175791910267201410747195838141542564536354583733909957213231365038967225193440410479056922940876360829530361527740217130221568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (317059955117846757752187014274937607931271723525882602238610696332407897908842533200116256445324001429019684734820662149199342439351621513512907990157081182208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-56411896903404426370501287864201570440798477481760017347847229119580804659092932831905333092181734780790309738530985257786560529506280 : Int) * 1372553918259076873386090970887175791910267201410747195838141542564536354583733909957213231365038967225193440410479056922940876360829530361527740217130221568 + (34469660179031401408211735167772827110790402502525284018989421119447433177821999009568314945859214482993148367476161021629530029296875 : Int) * 1629041421095664799786866982858420156271964738739763489803351173816505767440150186795694862181406038490223476637549383019243307538460353) * (317059955117846757752187014274937607931271723525882602238610696332407897908842533200116256445324001429019684734820662149199342439351621513512907990157081182208 : Int) = (-10979434450645353186536202289245594006916573214341756652060098521427616404626133256129336944399390281449125841126254352739903760895918604145360605724854867955 : Int) * 1629041421095664799786866982858420156271964738739763489803351173816505767440150186795694862181406038490223476637549383019243307538460353 * 1372553918259076873386090970887175791910267201410747195838141542564536354583733909957213231365038967225193440410479056922940876360829530361527740217130221568 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G011082E2LogY * q11EdgeS004G011082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS004G011082E2LogY) * q11EdgeS004G011082E2LogP6) / ((1 : Rat) - (q11EdgeS004G011082E2LogY ^ 2))))) = N3.frac (-10979434450645353186536202289245594006916573214341756652060098521427616404626133256129336944399390281449125841126254352739903760895918604145360605724854867955) (317059955117846757752187014274937607931271723525882602238610696332407897908842533200116256445324001429019684734820662149199342439351621513512907990157081182208) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (317059955117846757752187014274937607931271723525882602238610696332407897908842533200116256445324001429019684734820662149199342439351621513512907990157081182208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1062088461066 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (317059955117846757752187014274937607931271723525882602238610696332407897908842533200116256445324001429019684734820662149199342439351621513512907990157081182208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-10979434450645353186536202289245594006916573214341756652060098521427616404626133256129336944399390281449125841126254352739903760895918604145360605724854867955 : Int) * 1062088461066 + (1 : Int) * 317059955117846757752187014274937607931271723525882602238610696332407897908842533200116256445324001429019684734820662149199342439351621513512907990157081182208) * (317059955117846757752187014274937607931271723525882602238610696332407897908842533200116256445324001429019684734820662149199342439351621513512907990157081182208 : Int) = (-10979434450346828189098965177673840131218264641780037277785859867839126900082342161680235005642449461538112885196124132029943456014739820378126153316209940467 : Int) * 317059955117846757752187014274937607931271723525882602238610696332407897908842533200116256445324001429019684734820662149199342439351621513512907990157081182208 * 1062088461066 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G011082E2LogY * q11EdgeS004G011082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS004G011082E2LogY) * q11EdgeS004G011082E2LogP6) / ((1 : Rat) - (q11EdgeS004G011082E2LogY ^ 2))))) + ((q11EdgeS004G011082E2LogUp - q11EdgeS004G011082E2LogDown) / q11EdgeS004G011082E2LogDown)) = N3.frac (-10979434450346828189098965177673840131218264641780037277785859867839126900082342161680235005642449461538112885196124132029943456014739820378126153316209940467) (317059955117846757752187014274937607931271723525882602238610696332407897908842533200116256445324001429019684734820662149199342439351621513512907990157081182208) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (-1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G011082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (317059955117846757752187014274937607931271723525882602238610696332407897908842533200116256445324001429019684734820662149199342439351621513512907990157081182208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (151185967978404406429379946839779666867862569582883168334298465887264203028126970863397720549261093821058122985277491640662833423305330998188451762274304000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-10979434450346828189098965177673840131218264641780037277785859867839126900082342161680235005642449461538112885196124132029943456014739820378126153316209940467 : Int) * 1000000000000000000000 + (-693147180559945309417 : Int) * 317059955117846757752187014274937607931271723525882602238610696332407897908842533200116256445324001429019684734820662149199342439351621513512907990157081182208) * (151185967978404406429379946839779666867862569582883168334298465887264203028126970863397720549261093821058122985277491640662833423305330998188451762274304000000000000000000000 : Int) = (-110029529766438060126005825244572252684285272788491725220939523252010348876657680794057165787670515839589951537425561637069298833295766507107073538559778990801572697851680143 : Int) * 317059955117846757752187014274937607931271723525882602238610696332407897908842533200116256445324001429019684734820662149199342439351621513512907990157081182208 * 1000000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G011082E2LogY * q11EdgeS004G011082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS004G011082E2LogY) * q11EdgeS004G011082E2LogP6) / ((1 : Rat) - (q11EdgeS004G011082E2LogY ^ 2))))) + ((q11EdgeS004G011082E2LogUp - q11EdgeS004G011082E2LogDown) / q11EdgeS004G011082E2LogDown)) + ((q11EdgeS004G011082E2LogK : Rat) * L2.lo)) = N3.frac (-110029529766438060126005825244572252684285272788491725220939523252010348876657680794057165787670515839589951537425561637069298833295766507107073538559778990801572697851680143) (151185967978404406429379946839779666867862569582883168334298465887264203028126970863397720549261093821058122985277491640662833423305330998188451762274304000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (151185967978404406429379946839779666867862569582883168334298465887264203028126970863397720549261093821058122985277491640662833423305330998188451762274304000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-800198252489 : Int) * 151185967978404406429379946839779666867862569582883168334298465887264203028126970863397720549261093821058122985277491640662833423305330998188451762274304000000000000000000000 ≤ (-110029529766580407937595172153948546410682352927882750777661542229686043718042175052622446010941855788555763159034506138579023843291118981466789304380058925327783915727235697 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 96448458671770887104493167699764192222194102538081208985727746298453127771431445459334750842190458581530880622418101434093702671080440729025201526793728459955871974716080128 rfl
  have hInt115 : (-110029529766580407937595172153948546410682352927882750777661542229686043718042175052622446010941855788555763159034506138579023843291118981466789304380058925327783915727235697 : Int) * 1099511627776 < ((-800198252489 : Int)+1) * 151185967978404406429379946839779666867862569582883168334298465887264203028126970863397720549261093821058122985277491640662833423305330998188451762274304000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54737509306633519324886779140015474645668467044801959348570719588811075256695525404062969707070635239527242362859390206569130752224890269163250235480575540044128025283919871 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G011082E2LogY * q11EdgeS004G011082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS004G011082E2LogY) * q11EdgeS004G011082E2LogP6) / ((1 : Rat) - (q11EdgeS004G011082E2LogY ^ 2))))) + ((q11EdgeS004G011082E2LogK : Rat) * L2.hi))) = N3.frac (-800198252489) 1099511627776 := root129_rdn_cert (-800198252489 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (151185967978404406429379946839779666867862569582883168334298465887264203028126970863397720549261093821058122985277491640662833423305330998188451762274304000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-800198252487 : Int)-1) * 151185967978404406429379946839779666867862569582883168334298465887264203028126970863397720549261093821058122985277491640662833423305330998188451762274304000000000000000000000 < (-110029529766438060126005825244572252684285272788491725220939523252010348876657680794057165787670515839589951537425561637069298833295766507107073538559778990801572697851680143 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101775564724320658664196692876734889149679020192641745536795920493700336464941963242588733308985668608701502613343245027558738525895494768583164447424623964299347753573548031 rfl
  have hInt119 : (-110029529766438060126005825244572252684285272788491725220939523252010348876657680794057165787670515839589951537425561637069298833295766507107073538559778990801572697851680143 : Int) * 1099511627776 ≤ (-800198252487 : Int) * 151185967978404406429379946839779666867862569582883168334298465887264203028126970863397720549261093821058122985277491640662833423305330998188451762274304000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49410403254083747765183253963044777718183549390241422797502545393563866563185007620808987240275425212356620371934246613104094897409836229605287314849680035700652246426451968 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G011082E2LogY * q11EdgeS004G011082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS004G011082E2LogY) * q11EdgeS004G011082E2LogP6) / ((1 : Rat) - (q11EdgeS004G011082E2LogY ^ 2))))) + ((q11EdgeS004G011082E2LogUp - q11EdgeS004G011082E2LogDown) / q11EdgeS004G011082E2LogDown)) + ((q11EdgeS004G011082E2LogK : Rat) * L2.lo))) = N3.frac (-800198252487) 1099511627776 := root129_rup_cert (-800198252487 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G011082E2LogPositive.lo = N3.frac (-800198252489) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G011082E2LogPositive.hi = N3.frac (-800198252487) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-800198252489 : Int) * 1099511627776 = (-800198252489 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G011082E2LogY * q11EdgeS004G011082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS004G011082E2LogY) * q11EdgeS004G011082E2LogP6) / ((1 : Rat) - (q11EdgeS004G011082E2LogY ^ 2))))) + ((q11EdgeS004G011082E2LogK : Rat) * L2.hi))) = q11EdgeS004G011082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-800198252487 : Int) * 1099511627776 = (-800198252487 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G011082E2LogY * q11EdgeS004G011082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS004G011082E2LogY) * q11EdgeS004G011082E2LogP6) / ((1 : Rat) - (q11EdgeS004G011082E2LogY ^ 2))))) + ((q11EdgeS004G011082E2LogUp - q11EdgeS004G011082E2LogDown) / q11EdgeS004G011082E2LogDown)) + ((q11EdgeS004G011082E2LogK : Rat) * L2.lo))) = q11EdgeS004G011082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G011082E2LogValue : QI := ⟨((-800198252489 : Rat) / 1099511627776), ((-800198252487 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G011082E2LogValue_exact : logI q11EdgeS004G011082E2LogArgument = q11EdgeS004G011082E2LogValue := by
  refine q11LogI082_exact q11EdgeS004G011082E2LogArgument q11EdgeS004G011082E2LogK q11EdgeS004G011082E2LogPositive q11EdgeS004G011082E2LogValue q11EdgeS004G011082E2LogK_exact q11EdgeS004G011082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G011082E2LogArgument = N3.frac (14794075952762891863399087980447128967347281) (30630703803961495498646065639406082025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (30630703803961495498646065639406082025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30630703803961495498646065639406082024999999 rfl
  have hInt7 : (0 : Int) * 30630703803961495498646065639406082025000000 < (14794075952762891863399087980447128967347281 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14794075952762891863399087980447128967347280 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G011082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G011082E2LogPositive.lo = N3.frac (-800198252489) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G011082E2LogPositive.hi = N3.frac (-800198252487) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G011082E2LogValue.lo = N3.frac (-800198252489) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G011082E2LogValue.hi = N3.frac (-800198252487) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-800198252489 : Int) * 1099511627776 = (-800198252489 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G011082E2LogPositive.lo = q11EdgeS004G011082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-800198252487 : Int) * 1099511627776 = (-800198252487 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G011082E2LogPositive.hi = q11EdgeS004G011082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G011082E2AtanMagnitude : Rat := ((882715467086025510409 : Rat) / 3743646532050000000000)
def q11EdgeS004G011082E2AtanReduced : Rat := ((882715467086025510409 : Rat) / 3743646532050000000000)
def q11EdgeS004G011082E2AtanRatio : Rat := ((-12516744923876350492 : Rat) / 932782446781530912377)
def q11EdgeS004G011082E2AtanDown : Rat := ((-14754036843 : Rat) / 1099511627776)
def q11EdgeS004G011082E2AtanUp : Rat := ((-7377018421 : Rat) / 549755813888)
def q11EdgeS004G011082E2AtanIndex : Nat := 1
theorem q11EdgeS004G011082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G011082E2AtanArgument = q11EdgeS004G011082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS004G011082E2AtanArgument = N3.frac (882715467086025510409) (3743646532050000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3743646532050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3743646532049999999999 rfl
  have hInt5 : (0 : Int) * 3743646532050000000000 ≤ (882715467086025510409 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 882715467086025510409 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G011082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G011082E2AtanMagnitude = N3.frac (882715467086025510409) (3743646532050000000000) := rfl
  have hInt8 : (3743646532050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3743646532050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (882715467086025510409 : Int) * 3743646532050000000000 = (882715467086025510409 : Int) * 3743646532050000000000 := rfl
  have hBridge11 : q11EdgeS004G011082E2AtanArgument = q11EdgeS004G011082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G011082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS004G011082E2AtanMagnitude = q11EdgeS004G011082E2AtanReduced := by
  have hBridge1 : q11EdgeS004G011082E2AtanMagnitude = N3.frac (882715467086025510409) (3743646532050000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (3743646532050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3743646532049999999999 rfl
  have hInt4 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt5 : (882715467086025510409 : Int) * 1 ≤ (1 : Int) * 3743646532050000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2860931064963974489591 rfl
  have hBridge6 : q11EdgeS004G011082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G011082E2AtanReduced = N3.frac (882715467086025510409) (3743646532050000000000) := rfl
  have hInt8 : (3743646532050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3743646532050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (882715467086025510409 : Int) * 3743646532050000000000 = (882715467086025510409 : Int) * 3743646532050000000000 := rfl
  have hBridge11 : q11EdgeS004G011082E2AtanMagnitude = q11EdgeS004G011082E2AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G011082E2AtanIndex_exact : atIdx q11EdgeS004G011082E2AtanReduced = q11EdgeS004G011082E2AtanIndex := by
  have hBridge1 : q11EdgeS004G011082E2AtanReduced = N3.frac (882715467086025510409) (3743646532050000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (3743646532050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3743646532049999999999 rfl
  have hInt12 : (1 : Int) * 3743646532050000000000 ≤ (882715467086025510409 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3318077204638204083272 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G011082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (3743646532050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3743646532049999999999 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (882715467086025510409 : Int) * 8 < (3 : Int) * 3743646532050000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4169215859461795916727 rfl
  have hBridge25 : q11EdgeS004G011082E2AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G011082E2AtanIndex]
theorem q11EdgeS004G011082E2AtanRatio_exact : (q11EdgeS004G011082E2AtanReduced - (q11EdgeS004G011082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS004G011082E2AtanReduced * ((q11EdgeS004G011082E2AtanIndex : Rat) / 4)) = q11EdgeS004G011082E2AtanRatio := by
  have hBridge1 : q11EdgeS004G011082E2AtanReduced = N3.frac (882715467086025510409) (3743646532050000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G011082E2AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G011082E2AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G011082E2AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G011082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3743646532050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3743646532050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((882715467086025510409 : Int) * 4 - (1 : Int) * 3743646532050000000000) * (3743646532050000000000 : Int) = (-53196165926474489591 : Int) * 3743646532050000000000 * 4 := rfl
  have hBridge16 : (q11EdgeS004G011082E2AtanReduced - ((q11EdgeS004G011082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (-53196165926474489591) (3743646532050000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3743646532050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14974586128200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (882715467086025510409 : Int) * (1 : Int) * (14974586128200000000000 : Int) = (882715467086025510409 : Int) * 3743646532050000000000 * 4 := rfl
  have hBridge22 : (q11EdgeS004G011082E2AtanReduced * ((q11EdgeS004G011082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (882715467086025510409) (14974586128200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (14974586128200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14974586128200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 14974586128200000000000 + (882715467086025510409 : Int) * 1) * (14974586128200000000000 : Int) = (15857301595286025510409 : Int) * 1 * 14974586128200000000000 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G011082E2AtanReduced * ((q11EdgeS004G011082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (15857301595286025510409) (14974586128200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3743646532050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (14974586128200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (932782446781530912377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15857301595286025510409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-53196165926474489591 : Int) * 14974586128200000000000 * (932782446781530912377 : Int) = (-12516744923876350492 : Int) * 3743646532050000000000 * (15857301595286025510409 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G011082E2AtanReduced - ((q11EdgeS004G011082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G011082E2AtanReduced * ((q11EdgeS004G011082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-12516744923876350492) (932782446781530912377) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G011082E2AtanRatio = N3.frac (-12516744923876350492) (932782446781530912377) := rfl
  have hInt35 : (932782446781530912377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (932782446781530912377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-12516744923876350492 : Int) * 932782446781530912377 = (-12516744923876350492 : Int) * 932782446781530912377 := rfl
  have hBridge38 : ((q11EdgeS004G011082E2AtanReduced - ((q11EdgeS004G011082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G011082E2AtanReduced * ((q11EdgeS004G011082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G011082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G011082E2AtanDown_exact : rdn q11EdgeS004G011082E2AtanRatio = q11EdgeS004G011082E2AtanDown := by
  have hBridge1 : q11EdgeS004G011082E2AtanRatio = N3.frac (-12516744923876350492) (932782446781530912377) := rfl
  have hInt2 : 0 < (932782446781530912377 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-14754036843 : Int) * 932782446781530912377 ≤ (-12516744923876350492 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 610122515944444240019 rfl
  have hInt4 : (-12516744923876350492 : Int) * 1099511627776 < ((-14754036843 : Int)+1) * 932782446781530912377 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 322659930837086672357 rfl
  have hBridge5 : (rdn q11EdgeS004G011082E2AtanRatio) = N3.frac (-14754036843) 1099511627776 := root129_rdn_cert (-14754036843 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G011082E2AtanDown = N3.frac (-14754036843) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-14754036843 : Int) * 1099511627776 = (-14754036843 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G011082E2AtanRatio) = q11EdgeS004G011082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G011082E2AtanUp_exact : rup q11EdgeS004G011082E2AtanRatio = q11EdgeS004G011082E2AtanUp := by
  have hBridge1 : q11EdgeS004G011082E2AtanRatio = N3.frac (-12516744923876350492) (932782446781530912377) := rfl
  have hInt2 : 0 < (932782446781530912377 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-14754036842 : Int)-1) * 932782446781530912377 < (-12516744923876350492 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 610122515944444240018 rfl
  have hInt4 : (-12516744923876350492 : Int) * 1099511627776 ≤ (-14754036842 : Int) * 932782446781530912377 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 322659930837086672358 rfl
  have hBridge5 : (rup q11EdgeS004G011082E2AtanRatio) = N3.frac (-14754036842) 1099511627776 := root129_rup_cert (-14754036842 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G011082E2AtanUp = N3.frac (-7377018421) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-14754036842 : Int) * 549755813888 = (-7377018421 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G011082E2AtanRatio) = q11EdgeS004G011082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G011082E2AtanH0 : Rat := ((142015219855767021330307867314039384342767577982096663898394613674230678002012849200492548019448031041409558327236168751491 : Rat) / (55 * 2 ^ 400))
def q11EdgeS004G011082E2AtanH1 : Rat := ((117466596474476234397686725834274390908289561484650419906986694581191158672506200528037074173694383 : Rat) / (165 * 2 ^ 320))
def q11EdgeS004G011082E2AtanH2 : Rat := ((19432818375291803782311832120770010442701476648340057909985240694705800051 : Rat) / (55 * 2 ^ 240))
def q11EdgeS004G011082E2AtanH3 : Rat := ((16074266854546883372164108320873414186949619187671 : Rat) / (77 * 2 ^ 160))
def q11EdgeS004G011082E2AtanH4 : Rat := ((13296224881332439509108095 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G011082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G011082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G011082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G011082E2AtanP1 : Rat := ((217681603164601406649 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G011082E2AtanP2 : Rat := ((47385280356311005137911979764829461409201 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G011082E2AtanP3 : Rat := ((10314903794365874566067935198331018289220866194754546391177449 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G011082E2AtanP4 : Rat := ((2245364794446193618040327935410693604360180181856979939868182477046481708767458401 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G011082E2AtanP5 : Rat := ((488774608144403127629374516099124848116821996149892447626101097341267115235543543185069611841192308249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G011082E2AtanP6 : Rat := ((106397240287023516335458361076116925917150989705465795522659590638623865125513882220642524942530458934957123886104606147601 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G011082E2AtanH6_exact : hsum (-q11EdgeS004G011082E2AtanDown ^ 2) 6 0 = q11EdgeS004G011082E2AtanH6 := by
  have hBridge1 : q11EdgeS004G011082E2AtanDown = N3.frac (-14754036843) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-14754036843 : Int) * (-14754036843 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (217681603164601406649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G011082E2AtanDown * q11EdgeS004G011082E2AtanDown) = N3.frac (217681603164601406649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082E2AtanDown ^ 2) = (q11EdgeS004G011082E2AtanDown * q11EdgeS004G011082E2AtanDown) := pow_two q11EdgeS004G011082E2AtanDown
  have hBridge8 : (q11EdgeS004G011082E2AtanDown ^ 2) = N3.frac (217681603164601406649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G011082E2AtanDown ^ 2)) = N3.frac (-217681603164601406649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (217681603164601406649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G011082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G011082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G011082E2AtanH5_exact : hsum (-q11EdgeS004G011082E2AtanDown ^ 2) 5 1 = q11EdgeS004G011082E2AtanH5 := by
  have hBridge1 : q11EdgeS004G011082E2AtanDown = N3.frac (-14754036843) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-14754036843 : Int) * (-14754036843 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (217681603164601406649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G011082E2AtanDown * q11EdgeS004G011082E2AtanDown) = N3.frac (217681603164601406649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082E2AtanDown ^ 2) = (q11EdgeS004G011082E2AtanDown * q11EdgeS004G011082E2AtanDown) := pow_two q11EdgeS004G011082E2AtanDown
  have hBridge8 : (q11EdgeS004G011082E2AtanDown ^ 2) = N3.frac (217681603164601406649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G011082E2AtanDown ^ 2)) = N3.frac (-217681603164601406649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (217681603164601406649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G011082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G011082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-217681603164601406649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G011082E2AtanDown ^ 2)) * q11EdgeS004G011082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G011082E2AtanDown ^ 2)) * q11EdgeS004G011082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G011082E2AtanDown ^ 2)) * q11EdgeS004G011082E2AtanH6)) = q11EdgeS004G011082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G011082E2AtanDown ^ 2) 5 0 q11EdgeS004G011082E2AtanH6 q11EdgeS004G011082E2AtanH5 q11EdgeS004G011082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_cc5d71d4bcd28de8 : q11EdgeS004G011082E2AtanH4 = N3.frac (13296224881332439509108095) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G011082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082E2AtanH4_exact : hsum (-q11EdgeS004G011082E2AtanDown ^ 2) 4 2 = q11EdgeS004G011082E2AtanH4 := by
  have hBridge1 : q11EdgeS004G011082E2AtanDown = N3.frac (-14754036843) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-14754036843 : Int) * (-14754036843 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (217681603164601406649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G011082E2AtanDown * q11EdgeS004G011082E2AtanDown) = N3.frac (217681603164601406649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082E2AtanDown ^ 2) = (q11EdgeS004G011082E2AtanDown * q11EdgeS004G011082E2AtanDown) := pow_two q11EdgeS004G011082E2AtanDown
  have hBridge8 : (q11EdgeS004G011082E2AtanDown ^ 2) = N3.frac (217681603164601406649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G011082E2AtanDown ^ 2)) = N3.frac (-217681603164601406649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (217681603164601406649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G011082E2AtanH4 = N3.frac (13296224881332439509108095) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cc5d71d4bcd28de8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G011082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-217681603164601406649 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-217681603164601406649 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G011082E2AtanDown ^ 2)) * q11EdgeS004G011082E2AtanH5) = N3.frac (-217681603164601406649) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-217681603164601406649 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13296224881332439509108095 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G011082E2AtanDown ^ 2)) * q11EdgeS004G011082E2AtanH5)) = N3.frac (13296224881332439509108095) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13296224881332439509108095 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13296224881332439509108095 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G011082E2AtanDown ^ 2)) * q11EdgeS004G011082E2AtanH5)) = q11EdgeS004G011082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G011082E2AtanDown ^ 2) 4 1 q11EdgeS004G011082E2AtanH5 q11EdgeS004G011082E2AtanH4 q11EdgeS004G011082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a8e8a4f81ee0f266 : q11EdgeS004G011082E2AtanH3 = N3.frac (16074266854546883372164108320873414186949619187671) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G011082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082E2AtanH3_exact : hsum (-q11EdgeS004G011082E2AtanDown ^ 2) 3 3 = q11EdgeS004G011082E2AtanH3 := by
  have hBridge1 : q11EdgeS004G011082E2AtanDown = N3.frac (-14754036843) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-14754036843 : Int) * (-14754036843 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (217681603164601406649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G011082E2AtanDown * q11EdgeS004G011082E2AtanDown) = N3.frac (217681603164601406649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082E2AtanDown ^ 2) = (q11EdgeS004G011082E2AtanDown * q11EdgeS004G011082E2AtanDown) := pow_two q11EdgeS004G011082E2AtanDown
  have hBridge8 : (q11EdgeS004G011082E2AtanDown ^ 2) = N3.frac (217681603164601406649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G011082E2AtanDown ^ 2)) = N3.frac (-217681603164601406649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (217681603164601406649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G011082E2AtanH3 = N3.frac (16074266854546883372164108320873414186949619187671) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a8e8a4f81ee0f266
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G011082E2AtanH4 = N3.frac (13296224881332439509108095) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cc5d71d4bcd28de8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-217681603164601406649 : Int) * (13296224881332439509108095 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-321593727578389725203548429385575609376969295 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G011082E2AtanDown ^ 2)) * q11EdgeS004G011082E2AtanH4) = N3.frac (-321593727578389725203548429385575609376969295) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-321593727578389725203548429385575609376969295 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16074266854546883372164108320873414186949619187671 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G011082E2AtanDown ^ 2)) * q11EdgeS004G011082E2AtanH4)) = N3.frac (16074266854546883372164108320873414186949619187671) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16074266854546883372164108320873414186949619187671 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16074266854546883372164108320873414186949619187671 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G011082E2AtanDown ^ 2)) * q11EdgeS004G011082E2AtanH4)) = q11EdgeS004G011082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G011082E2AtanDown ^ 2) 3 2 q11EdgeS004G011082E2AtanH4 q11EdgeS004G011082E2AtanH3 q11EdgeS004G011082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_3716c75ac955acbb : q11EdgeS004G011082E2AtanH2 = N3.frac (19432818375291803782311832120770010442701476648340057909985240694705800051) (((55 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G011082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082E2AtanH2_exact : hsum (-q11EdgeS004G011082E2AtanDown ^ 2) 2 4 = q11EdgeS004G011082E2AtanH2 := by
  have hBridge1 : q11EdgeS004G011082E2AtanDown = N3.frac (-14754036843) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-14754036843 : Int) * (-14754036843 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (217681603164601406649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G011082E2AtanDown * q11EdgeS004G011082E2AtanDown) = N3.frac (217681603164601406649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082E2AtanDown ^ 2) = (q11EdgeS004G011082E2AtanDown * q11EdgeS004G011082E2AtanDown) := pow_two q11EdgeS004G011082E2AtanDown
  have hBridge8 : (q11EdgeS004G011082E2AtanDown ^ 2) = N3.frac (217681603164601406649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G011082E2AtanDown ^ 2)) = N3.frac (-217681603164601406649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (217681603164601406649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G011082E2AtanH2 = N3.frac (19432818375291803782311832120770010442701476648340057909985240694705800051) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3716c75ac955acbb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G011082E2AtanH3 = N3.frac (16074266854546883372164108320873414186949619187671) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a8e8a4f81ee0f266
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-217681603164601406649 : Int) * (16074266854546883372164108320873414186949619187671 : Int) * (((11 * 2 ^ 240 : Nat) : Int) : Int) = (-499867454084768620888077480418646280169243458350125870485503902603497 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G011082E2AtanDown ^ 2)) * q11EdgeS004G011082E2AtanH3) = N3.frac (-499867454084768620888077480418646280169243458350125870485503902603497) (((11 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 240 : Nat) : Int) + (-499867454084768620888077480418646280169243458350125870485503902603497 : Int) * 5) * (((55 * 2 ^ 240 : Nat) : Int) : Int) = (19432818375291803782311832120770010442701476648340057909985240694705800051 : Int) * 5 * ((11 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G011082E2AtanDown ^ 2)) * q11EdgeS004G011082E2AtanH3)) = N3.frac (19432818375291803782311832120770010442701476648340057909985240694705800051) (((55 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (19432818375291803782311832120770010442701476648340057909985240694705800051 : Int) * ((55 * 2 ^ 240 : Nat) : Int) = (19432818375291803782311832120770010442701476648340057909985240694705800051 : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G011082E2AtanDown ^ 2)) * q11EdgeS004G011082E2AtanH3)) = q11EdgeS004G011082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G011082E2AtanDown ^ 2) 2 3 q11EdgeS004G011082E2AtanH3 q11EdgeS004G011082E2AtanH2 q11EdgeS004G011082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a4f5f6855328caa3 : q11EdgeS004G011082E2AtanH1 = N3.frac (117466596474476234397686725834274390908289561484650419906986694581191158672506200528037074173694383) (((165 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G011082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082E2AtanH1_exact : hsum (-q11EdgeS004G011082E2AtanDown ^ 2) 1 5 = q11EdgeS004G011082E2AtanH1 := by
  have hBridge1 : q11EdgeS004G011082E2AtanDown = N3.frac (-14754036843) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-14754036843 : Int) * (-14754036843 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (217681603164601406649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G011082E2AtanDown * q11EdgeS004G011082E2AtanDown) = N3.frac (217681603164601406649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082E2AtanDown ^ 2) = (q11EdgeS004G011082E2AtanDown * q11EdgeS004G011082E2AtanDown) := pow_two q11EdgeS004G011082E2AtanDown
  have hBridge8 : (q11EdgeS004G011082E2AtanDown ^ 2) = N3.frac (217681603164601406649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G011082E2AtanDown ^ 2)) = N3.frac (-217681603164601406649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (217681603164601406649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G011082E2AtanH1 = N3.frac (117466596474476234397686725834274390908289561484650419906986694581191158672506200528037074173694383) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a4f5f6855328caa3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G011082E2AtanH2 = N3.frac (19432818375291803782311832120770010442701476648340057909985240694705800051) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3716c75ac955acbb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-217681603164601406649 : Int) * (19432818375291803782311832120770010442701476648340057909985240694705800051 : Int) * (((55 * 2 ^ 320 : Nat) : Int) : Int) = (-4230167057940044679822668350325131619729081655160813366864616343642081809676574408613535939099 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G011082E2AtanDown ^ 2)) * q11EdgeS004G011082E2AtanH2) = N3.frac (-4230167057940044679822668350325131619729081655160813366864616343642081809676574408613535939099) (((55 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 320 : Nat) : Int) + (-4230167057940044679822668350325131619729081655160813366864616343642081809676574408613535939099 : Int) * 3) * (((165 * 2 ^ 320 : Nat) : Int) : Int) = (117466596474476234397686725834274390908289561484650419906986694581191158672506200528037074173694383 : Int) * 3 * ((55 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G011082E2AtanDown ^ 2)) * q11EdgeS004G011082E2AtanH2)) = N3.frac (117466596474476234397686725834274390908289561484650419906986694581191158672506200528037074173694383) (((165 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt31 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt32 : (117466596474476234397686725834274390908289561484650419906986694581191158672506200528037074173694383 : Int) * ((165 * 2 ^ 320 : Nat) : Int) = (117466596474476234397686725834274390908289561484650419906986694581191158672506200528037074173694383 : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G011082E2AtanDown ^ 2)) * q11EdgeS004G011082E2AtanH2)) = q11EdgeS004G011082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G011082E2AtanDown ^ 2) 1 4 q11EdgeS004G011082E2AtanH2 q11EdgeS004G011082E2AtanH1 q11EdgeS004G011082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b46f333751f84ef1 : q11EdgeS004G011082E2AtanH0 = N3.frac (142015219855767021330307867314039384342767577982096663898394613674230678002012849200492548019448031041409558327236168751491) (((55 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G011082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082E2AtanH0_exact : hsum (-q11EdgeS004G011082E2AtanDown ^ 2) 0 6 = q11EdgeS004G011082E2AtanH0 := by
  have hBridge1 : q11EdgeS004G011082E2AtanDown = N3.frac (-14754036843) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-14754036843 : Int) * (-14754036843 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (217681603164601406649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G011082E2AtanDown * q11EdgeS004G011082E2AtanDown) = N3.frac (217681603164601406649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082E2AtanDown ^ 2) = (q11EdgeS004G011082E2AtanDown * q11EdgeS004G011082E2AtanDown) := pow_two q11EdgeS004G011082E2AtanDown
  have hBridge8 : (q11EdgeS004G011082E2AtanDown ^ 2) = N3.frac (217681603164601406649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G011082E2AtanDown ^ 2)) = N3.frac (-217681603164601406649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (217681603164601406649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G011082E2AtanH0 = N3.frac (142015219855767021330307867314039384342767577982096663898394613674230678002012849200492548019448031041409558327236168751491) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b46f333751f84ef1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G011082E2AtanH1 = N3.frac (117466596474476234397686725834274390908289561484650419906986694581191158672506200528037074173694383) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a4f5f6855328caa3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt22 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-217681603164601406649 : Int) * (117466596474476234397686725834274390908289561484650419906986694581191158672506200528037074173694383 : Int) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (-8523439012951100767687146126268745366240623510629307291650935504941208913416504137946410959549687565116131264943384189 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G011082E2AtanDown ^ 2)) * q11EdgeS004G011082E2AtanH1) = N3.frac (-8523439012951100767687146126268745366240623510629307291650935504941208913416504137946410959549687565116131264943384189) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 400 : Nat) : Int) + (-8523439012951100767687146126268745366240623510629307291650935504941208913416504137946410959549687565116131264943384189 : Int) * 1) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (142015219855767021330307867314039384342767577982096663898394613674230678002012849200492548019448031041409558327236168751491 : Int) * 1 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G011082E2AtanDown ^ 2)) * q11EdgeS004G011082E2AtanH1)) = N3.frac (142015219855767021330307867314039384342767577982096663898394613674230678002012849200492548019448031041409558327236168751491) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (142015219855767021330307867314039384342767577982096663898394613674230678002012849200492548019448031041409558327236168751491 : Int) * ((55 * 2 ^ 400 : Nat) : Int) = (142015219855767021330307867314039384342767577982096663898394613674230678002012849200492548019448031041409558327236168751491 : Int) * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G011082E2AtanDown ^ 2)) * q11EdgeS004G011082E2AtanH1)) = q11EdgeS004G011082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G011082E2AtanDown ^ 2) 0 5 q11EdgeS004G011082E2AtanH1 q11EdgeS004G011082E2AtanH0 q11EdgeS004G011082E2AtanH1_exact hBridge33
theorem q11EdgeS004G011082E2AtanP0_exact : (q11EdgeS004G011082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G011082E2AtanP0 := by
  have hBridge1 : q11EdgeS004G011082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G011082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_13cc8ec224305989 : q11EdgeS004G011082E2AtanP1 = N3.frac (217681603164601406649) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G011082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082E2AtanP1_exact : (q11EdgeS004G011082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G011082E2AtanP1 := by
  have hBridge1 : q11EdgeS004G011082E2AtanP1 = N3.frac (217681603164601406649) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_13cc8ec224305989
  have hBridge2 : q11EdgeS004G011082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G011082E2AtanDown = N3.frac (-14754036843) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-14754036843 : Int) * (-14754036843 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (217681603164601406649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G011082E2AtanDown * q11EdgeS004G011082E2AtanDown) = N3.frac (217681603164601406649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082E2AtanDown ^ 2) = (q11EdgeS004G011082E2AtanDown * q11EdgeS004G011082E2AtanDown) := pow_two q11EdgeS004G011082E2AtanDown
  have hBridge10 : (q11EdgeS004G011082E2AtanDown ^ 2) = N3.frac (217681603164601406649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (217681603164601406649 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (217681603164601406649 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G011082E2AtanP0 * (q11EdgeS004G011082E2AtanDown ^ 2)) = N3.frac (217681603164601406649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (217681603164601406649 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (217681603164601406649 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G011082E2AtanP0 * (q11EdgeS004G011082E2AtanDown ^ 2)) = q11EdgeS004G011082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082E2AtanDown ^ 2) 0 q11EdgeS004G011082E2AtanP0 q11EdgeS004G011082E2AtanP1 q11EdgeS004G011082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_11c80968016c8fb5 : q11EdgeS004G011082E2AtanP2 = N3.frac (47385280356311005137911979764829461409201) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G011082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082E2AtanP2_exact : (q11EdgeS004G011082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G011082E2AtanP2 := by
  have hBridge1 : q11EdgeS004G011082E2AtanP2 = N3.frac (47385280356311005137911979764829461409201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_11c80968016c8fb5
  have hBridge2 : q11EdgeS004G011082E2AtanP1 = N3.frac (217681603164601406649) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_13cc8ec224305989
  have hBridge3 : q11EdgeS004G011082E2AtanDown = N3.frac (-14754036843) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-14754036843 : Int) * (-14754036843 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (217681603164601406649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G011082E2AtanDown * q11EdgeS004G011082E2AtanDown) = N3.frac (217681603164601406649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082E2AtanDown ^ 2) = (q11EdgeS004G011082E2AtanDown * q11EdgeS004G011082E2AtanDown) := pow_two q11EdgeS004G011082E2AtanDown
  have hBridge10 : (q11EdgeS004G011082E2AtanDown ^ 2) = N3.frac (217681603164601406649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (217681603164601406649 : Int) * (217681603164601406649 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (47385280356311005137911979764829461409201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G011082E2AtanP1 * (q11EdgeS004G011082E2AtanDown ^ 2)) = N3.frac (47385280356311005137911979764829461409201) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (47385280356311005137911979764829461409201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (47385280356311005137911979764829461409201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G011082E2AtanP1 * (q11EdgeS004G011082E2AtanDown ^ 2)) = q11EdgeS004G011082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082E2AtanDown ^ 2) 1 q11EdgeS004G011082E2AtanP1 q11EdgeS004G011082E2AtanP2 q11EdgeS004G011082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_179f75281814eaaa : q11EdgeS004G011082E2AtanP3 = N3.frac (10314903794365874566067935198331018289220866194754546391177449) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G011082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082E2AtanP3_exact : (q11EdgeS004G011082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G011082E2AtanP3 := by
  have hBridge1 : q11EdgeS004G011082E2AtanP3 = N3.frac (10314903794365874566067935198331018289220866194754546391177449) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_179f75281814eaaa
  have hBridge2 : q11EdgeS004G011082E2AtanP2 = N3.frac (47385280356311005137911979764829461409201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_11c80968016c8fb5
  have hBridge3 : q11EdgeS004G011082E2AtanDown = N3.frac (-14754036843) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-14754036843 : Int) * (-14754036843 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (217681603164601406649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G011082E2AtanDown * q11EdgeS004G011082E2AtanDown) = N3.frac (217681603164601406649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082E2AtanDown ^ 2) = (q11EdgeS004G011082E2AtanDown * q11EdgeS004G011082E2AtanDown) := pow_two q11EdgeS004G011082E2AtanDown
  have hBridge10 : (q11EdgeS004G011082E2AtanDown ^ 2) = N3.frac (217681603164601406649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (47385280356311005137911979764829461409201 : Int) * (217681603164601406649 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (10314903794365874566067935198331018289220866194754546391177449 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G011082E2AtanP2 * (q11EdgeS004G011082E2AtanDown ^ 2)) = N3.frac (10314903794365874566067935198331018289220866194754546391177449) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10314903794365874566067935198331018289220866194754546391177449 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (10314903794365874566067935198331018289220866194754546391177449 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G011082E2AtanP2 * (q11EdgeS004G011082E2AtanDown ^ 2)) = q11EdgeS004G011082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082E2AtanDown ^ 2) 2 q11EdgeS004G011082E2AtanP2 q11EdgeS004G011082E2AtanP3 q11EdgeS004G011082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_2082b5626fc2762a : q11EdgeS004G011082E2AtanP4 = N3.frac (2245364794446193618040327935410693604360180181856979939868182477046481708767458401) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G011082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082E2AtanP4_exact : (q11EdgeS004G011082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G011082E2AtanP4 := by
  have hBridge1 : q11EdgeS004G011082E2AtanP4 = N3.frac (2245364794446193618040327935410693604360180181856979939868182477046481708767458401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2082b5626fc2762a
  have hBridge2 : q11EdgeS004G011082E2AtanP3 = N3.frac (10314903794365874566067935198331018289220866194754546391177449) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_179f75281814eaaa
  have hBridge3 : q11EdgeS004G011082E2AtanDown = N3.frac (-14754036843) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-14754036843 : Int) * (-14754036843 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (217681603164601406649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G011082E2AtanDown * q11EdgeS004G011082E2AtanDown) = N3.frac (217681603164601406649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082E2AtanDown ^ 2) = (q11EdgeS004G011082E2AtanDown * q11EdgeS004G011082E2AtanDown) := pow_two q11EdgeS004G011082E2AtanDown
  have hBridge10 : (q11EdgeS004G011082E2AtanDown ^ 2) = N3.frac (217681603164601406649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10314903794365874566067935198331018289220866194754546391177449 : Int) * (217681603164601406649 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (2245364794446193618040327935410693604360180181856979939868182477046481708767458401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G011082E2AtanP3 * (q11EdgeS004G011082E2AtanDown ^ 2)) = N3.frac (2245364794446193618040327935410693604360180181856979939868182477046481708767458401) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2245364794446193618040327935410693604360180181856979939868182477046481708767458401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (2245364794446193618040327935410693604360180181856979939868182477046481708767458401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G011082E2AtanP3 * (q11EdgeS004G011082E2AtanDown ^ 2)) = q11EdgeS004G011082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082E2AtanDown ^ 2) 3 q11EdgeS004G011082E2AtanP3 q11EdgeS004G011082E2AtanP4 q11EdgeS004G011082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_19bf478319eb8efb : q11EdgeS004G011082E2AtanP5 = N3.frac (488774608144403127629374516099124848116821996149892447626101097341267115235543543185069611841192308249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G011082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082E2AtanP5_exact : (q11EdgeS004G011082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G011082E2AtanP5 := by
  have hBridge1 : q11EdgeS004G011082E2AtanP5 = N3.frac (488774608144403127629374516099124848116821996149892447626101097341267115235543543185069611841192308249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_19bf478319eb8efb
  have hBridge2 : q11EdgeS004G011082E2AtanP4 = N3.frac (2245364794446193618040327935410693604360180181856979939868182477046481708767458401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2082b5626fc2762a
  have hBridge3 : q11EdgeS004G011082E2AtanDown = N3.frac (-14754036843) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-14754036843 : Int) * (-14754036843 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (217681603164601406649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G011082E2AtanDown * q11EdgeS004G011082E2AtanDown) = N3.frac (217681603164601406649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082E2AtanDown ^ 2) = (q11EdgeS004G011082E2AtanDown * q11EdgeS004G011082E2AtanDown) := pow_two q11EdgeS004G011082E2AtanDown
  have hBridge10 : (q11EdgeS004G011082E2AtanDown ^ 2) = N3.frac (217681603164601406649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2245364794446193618040327935410693604360180181856979939868182477046481708767458401 : Int) * (217681603164601406649 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (488774608144403127629374516099124848116821996149892447626101097341267115235543543185069611841192308249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G011082E2AtanP4 * (q11EdgeS004G011082E2AtanDown ^ 2)) = N3.frac (488774608144403127629374516099124848116821996149892447626101097341267115235543543185069611841192308249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (488774608144403127629374516099124848116821996149892447626101097341267115235543543185069611841192308249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (488774608144403127629374516099124848116821996149892447626101097341267115235543543185069611841192308249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G011082E2AtanP4 * (q11EdgeS004G011082E2AtanDown ^ 2)) = q11EdgeS004G011082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082E2AtanDown ^ 2) 4 q11EdgeS004G011082E2AtanP4 q11EdgeS004G011082E2AtanP5 q11EdgeS004G011082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a9132a66e10b3a95 : q11EdgeS004G011082E2AtanP6 = N3.frac (106397240287023516335458361076116925917150989705465795522659590638623865125513882220642524942530458934957123886104606147601) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G011082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082E2AtanP6_exact : (q11EdgeS004G011082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G011082E2AtanP6 := by
  have hBridge1 : q11EdgeS004G011082E2AtanP6 = N3.frac (106397240287023516335458361076116925917150989705465795522659590638623865125513882220642524942530458934957123886104606147601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a9132a66e10b3a95
  have hBridge2 : q11EdgeS004G011082E2AtanP5 = N3.frac (488774608144403127629374516099124848116821996149892447626101097341267115235543543185069611841192308249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_19bf478319eb8efb
  have hBridge3 : q11EdgeS004G011082E2AtanDown = N3.frac (-14754036843) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-14754036843 : Int) * (-14754036843 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (217681603164601406649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G011082E2AtanDown * q11EdgeS004G011082E2AtanDown) = N3.frac (217681603164601406649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082E2AtanDown ^ 2) = (q11EdgeS004G011082E2AtanDown * q11EdgeS004G011082E2AtanDown) := pow_two q11EdgeS004G011082E2AtanDown
  have hBridge10 : (q11EdgeS004G011082E2AtanDown ^ 2) = N3.frac (217681603164601406649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (488774608144403127629374516099124848116821996149892447626101097341267115235543543185069611841192308249 : Int) * (217681603164601406649 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (106397240287023516335458361076116925917150989705465795522659590638623865125513882220642524942530458934957123886104606147601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G011082E2AtanP5 * (q11EdgeS004G011082E2AtanDown ^ 2)) = N3.frac (106397240287023516335458361076116925917150989705465795522659590638623865125513882220642524942530458934957123886104606147601) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (106397240287023516335458361076116925917150989705465795522659590638623865125513882220642524942530458934957123886104606147601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (106397240287023516335458361076116925917150989705465795522659590638623865125513882220642524942530458934957123886104606147601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G011082E2AtanP5 * (q11EdgeS004G011082E2AtanDown ^ 2)) = q11EdgeS004G011082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082E2AtanDown ^ 2) 5 q11EdgeS004G011082E2AtanP5 q11EdgeS004G011082E2AtanP6 q11EdgeS004G011082E2AtanP5_exact hBridge19
def q11EdgeS004G011082E2AtanSeries : QI := ⟨((-2533059593299413213928959952626187577879760127422912754139529325305468921598064339561543405310448292794133790756393372527360892151894172631519412588027193793 : Rat) / (55 * 2 ^ 520)), ((-2533059593127717043661567097071865060273902881825914699609282117377488525805805975569180969205020926478708267306334059739270807419251572484817487046988387903 : Rat) / (55 * 2 ^ 520))⟩
def q11EdgeS004G011082E2AtanShifted : QI := ⟨((4168938314973753895079756791448379265222160563845759463898634397675954087561654708547596533258394717108121296056902614686585737143405060186481230621186946424455461246381071 : Rat) / (5245208740234375 * 2 ^ 520)), ((4168938314990128117896696786914755193331316389417437118306141926880881741189904244513284028603729575924474741461569449833665336701202878116582971923774762786807028663145457 : Rat) / (5245208740234375 * 2 ^ 520))⟩
def q11EdgeS004G011082E2AtanPositive : QI := ⟨((4168938314973753895079756791448379265222160563845759463898634397675954087561654708547596533258394717108121296056902614686585737143405060186481230621186946424455461246381071 : Rat) / (5245208740234375 * 2 ^ 520)), ((4168938314990128117896696786914755193331316389417437118306141926880881741189904244513284028603729575924474741461569449833665336701202878116582971923774762786807028663145457 : Rat) / (5245208740234375 * 2 ^ 520))⟩
def q11EdgeS004G011082E2AtanValue : QI := ⟨((254603737273 : Rat) / 1099511627776), ((254603737275 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_2925e26eba2e9d14 : q11EdgeS004G011082E2AtanSeries.lo = N3.frac (-2533059593299413213928959952626187577879760127422912754139529325305468921598064339561543405310448292794133790756393372527360892151894172631519412588027193793) (((55 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G011082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e7aa1be0f390d55b : q11EdgeS004G011082E2AtanSeries.hi = N3.frac (-2533059593127717043661567097071865060273902881825914699609282117377488525805805975569180969205020926478708267306334059739270807419251572484817487046988387903) (((55 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G011082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082E2AtanSeries_exact : atser q11EdgeS004G011082E2AtanRatio = q11EdgeS004G011082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G011082E2AtanRatio q11EdgeS004G011082E2AtanDown q11EdgeS004G011082E2AtanUp q11EdgeS004G011082E2AtanH0 q11EdgeS004G011082E2AtanP6 q11EdgeS004G011082E2AtanSeries
    q11EdgeS004G011082E2AtanDown_exact q11EdgeS004G011082E2AtanUp_exact q11EdgeS004G011082E2AtanH0_exact q11EdgeS004G011082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G011082E2AtanDown = N3.frac (-14754036843) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G011082E2AtanUp = N3.frac (-7377018421) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G011082E2AtanH0 = N3.frac (142015219855767021330307867314039384342767577982096663898394613674230678002012849200492548019448031041409558327236168751491) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b46f333751f84ef1
  have hBridge7 : q11EdgeS004G011082E2AtanP6 = N3.frac (106397240287023516335458361076116925917150989705465795522659590638623865125513882220642524942530458934957123886104606147601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a9132a66e10b3a95
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-14754036843 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14754036842 rfl
  have hBridge11 : q11EdgeS004G011082E2AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt15 : (-14754036843 : Int) * (142015219855767021330307867314039384342767577982096663898394613674230678002012849200492548019448031041409558327236168751491 : Int) * (((55 * 2 ^ 440 : Nat) : Int) : Int) = (-2095297786018731778731729146884092527746230186133729773544302138702351022922567205263470147225882930508764282212399884121663525182913 : Int) * 1099511627776 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G011082E2AtanDown * q11EdgeS004G011082E2AtanH0) = N3.frac (-2095297786018731778731729146884092527746230186133729773544302138702351022922567205263470147225882930508764282212399884121663525182913) (((55 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G011082E2AtanDown) = N3.frac (14754036843) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-14754036843) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (14754036843 : Int) * (106397240287023516335458361076116925917150989705465795522659590638623865125513882220642524942530458934957123886104606147601 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1569788803188268854820765006609426252357547267708356065617624041629554404880894637591322468134640848776055946440902694853709450063643 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G011082E2AtanDown) * q11EdgeS004G011082E2AtanP6) = N3.frac (1569788803188268854820765006609426252357547267708356065617624041629554404880894637591322468134640848776055946440902694853709450063643) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1569788803188268854820765006609426252357547267708356065617624041629554404880894637591322468134640848776055946440902694853709450063643 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (120752984860636065755443462046878942489042097516027389662894157048427261913914972122409420625741603752004303572377130373362265389511 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G011082E2AtanDown) * q11EdgeS004G011082E2AtanP6) / (13 : Rat)) = N3.frac (120752984860636065755443462046878942489042097516027389662894157048427261913914972122409420625741603752004303572377130373362265389511) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt32 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt33 : ((-2095297786018731778731729146884092527746230186133729773544302138702351022922567205263470147225882930508764282212399884121663525182913 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (120752984860636065755443462046878942489042097516027389662894157048427261913914972122409420625741603752004303572377130373362265389511 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((55 * 2 ^ 520 : Nat) : Int) : Int) = (-2533059593299413213928959952626187577879760127422912754139529325305468921598064339561543405310448292794133790756393372527360892151894172631519412588027193793 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G011082E2AtanDown * q11EdgeS004G011082E2AtanH0) - (((-q11EdgeS004G011082E2AtanDown) * q11EdgeS004G011082E2AtanP6) / (13 : Rat))) = N3.frac (-2533059593299413213928959952626187577879760127422912754139529325305468921598064339561543405310448292794133790756393372527360892151894172631519412588027193793) (((55 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt36 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt37 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt38 : ((-2095297786018731778731729146884092527746230186133729773544302138702351022922567205263470147225882930508764282212399884121663525182913 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (120752984860636065755443462046878942489042097516027389662894157048427261913914972122409420625741603752004303572377130373362265389511 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((55 * 2 ^ 520 : Nat) : Int) : Int) = (-2533059593299413213928946669797852907912527028642087597455855530674742158585201421204268078311637762147200325720124540950948171678501211147178342738834347583 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G011082E2AtanDown * q11EdgeS004G011082E2AtanH0) + (((-q11EdgeS004G011082E2AtanDown) * q11EdgeS004G011082E2AtanP6) / (13 : Rat))) = N3.frac (-2533059593299413213928946669797852907912527028642087597455855530674742158585201421204268078311637762147200325720124540950948171678501211147178342738834347583) (((55 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-7377018421 : Int) * 1099511627776 - (-14754036843 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G011082E2AtanUp - q11EdgeS004G011082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt48 : ((-2533059593299413213928946669797852907912527028642087597455855530674742158585201421204268078311637762147200325720124540950948171678501211147178342738834347583 : Int) * 1099511627776 + (1 : Int) * ((55 * 2 ^ 520 : Nat) : Int)) * (((55 * 2 ^ 520 : Nat) : Int) : Int) = (-2533059593127717043661567097071865060273902881825914699609282117377488525805805975569180969205020926478708267306334059739270807419251572484817487046988387903 : Int) * ((55 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G011082E2AtanDown * q11EdgeS004G011082E2AtanH0) + (((-q11EdgeS004G011082E2AtanDown) * q11EdgeS004G011082E2AtanP6) / (13 : Rat))) + (q11EdgeS004G011082E2AtanUp - q11EdgeS004G011082E2AtanDown)) = N3.frac (-2533059593127717043661567097071865060273902881825914699609282117377488525805805975569180969205020926478708267306334059739270807419251572484817487046988387903) (((55 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G011082E2AtanSeries.lo = N3.frac (-2533059593299413213928959952626187577879760127422912754139529325305468921598064339561543405310448292794133790756393372527360892151894172631519412588027193793) (((55 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2925e26eba2e9d14
  have hBridge53 : q11EdgeS004G011082E2AtanSeries.hi = N3.frac (-2533059593127717043661567097071865060273902881825914699609282117377488525805805975569180969205020926478708267306334059739270807419251572484817487046988387903) (((55 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e7aa1be0f390d55b
  have hInt54 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt55 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt56 : (-2533059593299413213928959952626187577879760127422912754139529325305468921598064339561543405310448292794133790756393372527360892151894172631519412588027193793 : Int) * ((55 * 2 ^ 520 : Nat) : Int) = (-2533059593299413213928959952626187577879760127422912754139529325305468921598064339561543405310448292794133790756393372527360892151894172631519412588027193793 : Int) * ((55 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G011082E2AtanDown * q11EdgeS004G011082E2AtanH0) - (((-q11EdgeS004G011082E2AtanDown) * q11EdgeS004G011082E2AtanP6) / (13 : Rat))) = q11EdgeS004G011082E2AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt59 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt60 : (-2533059593127717043661567097071865060273902881825914699609282117377488525805805975569180969205020926478708267306334059739270807419251572484817487046988387903 : Int) * ((55 * 2 ^ 520 : Nat) : Int) = (-2533059593127717043661567097071865060273902881825914699609282117377488525805805975569180969205020926478708267306334059739270807419251572484817487046988387903 : Int) * ((55 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G011082E2AtanDown * q11EdgeS004G011082E2AtanH0) + (((-q11EdgeS004G011082E2AtanDown) * q11EdgeS004G011082E2AtanP6) / (13 : Rat))) + (q11EdgeS004G011082E2AtanUp - q11EdgeS004G011082E2AtanDown)) = q11EdgeS004G011082E2AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_300afe1bf770c147 : q11EdgeS004G011082E2AtanShifted.lo = N3.frac (4168938314973753895079756791448379265222160563845759463898634397675954087561654708547596533258394717108121296056902614686585737143405060186481230621186946424455461246381071) (((5245208740234375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G011082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ec84f1358ea73295 : q11EdgeS004G011082E2AtanShifted.hi = N3.frac (4168938314990128117896696786914755193331316389417437118306141926880881741189904244513284028603729575924474741461569449833665336701202878116582971923774762786807028663145457) (((5245208740234375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G011082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082E2AtanShifted_exact : atanS q11EdgeS004G011082E2AtanReduced = q11EdgeS004G011082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G011082E2AtanReduced q11EdgeS004G011082E2AtanRatio q11EdgeS004G011082E2AtanIndex q11EdgeS004G011082E2AtanSeries q11EdgeS004G011082E2AtanShifted
    q11EdgeS004G011082E2AtanIndex_exact q11EdgeS004G011082E2AtanRatio_exact q11EdgeS004G011082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G011082E2AtanSeries.lo = N3.frac (-2533059593299413213928959952626187577879760127422912754139529325305468921598064339561543405310448292794133790756393372527360892151894172631519412588027193793) (((55 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2925e26eba2e9d14
  have hBridge9 : q11EdgeS004G011082E2AtanSeries.hi = N3.frac (-2533059593127717043661567097071865060273902881825914699609282117377488525805805975569180969205020926478708267306334059739270807419251572484817487046988387903) (((55 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e7aa1be0f390d55b
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt12 : (((5245208740234375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5245208740234375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5245208740234374)
  have hInt13 : ((244978663126864154172 : Int) * ((55 * 2 ^ 520 : Nat) : Int) + (-2533059593299413213928959952626187577879760127422912754139529325305468921598064339561543405310448292794133790756393372527360892151894172631519412588027193793 : Int) * 1000000000000000000000) * (((5245208740234375 * 2 ^ 520 : Nat) : Int) : Int) = (4168938314973753895079756791448379265222160563845759463898634397675954087561654708547596533258394717108121296056902614686585737143405060186481230621186946424455461246381071 : Int) * 1000000000000000000000 * ((55 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G011082E2AtanSeries.lo) = N3.frac (4168938314973753895079756791448379265222160563845759463898634397675954087561654708547596533258394717108121296056902614686585737143405060186481230621186946424455461246381071) (((5245208740234375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt17 : (((5245208740234375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5245208740234375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5245208740234374)
  have hInt18 : ((244978663126864154174 : Int) * ((55 * 2 ^ 520 : Nat) : Int) + (-2533059593127717043661567097071865060273902881825914699609282117377488525805805975569180969205020926478708267306334059739270807419251572484817487046988387903 : Int) * 1000000000000000000000) * (((5245208740234375 * 2 ^ 520 : Nat) : Int) : Int) = (4168938314990128117896696786914755193331316389417437118306141926880881741189904244513284028603729575924474741461569449833665336701202878116582971923774762786807028663145457 : Int) * 1000000000000000000000 * ((55 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G011082E2AtanSeries.hi) = N3.frac (4168938314990128117896696786914755193331316389417437118306141926880881741189904244513284028603729575924474741461569449833665336701202878116582971923774762786807028663145457) (((5245208740234375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G011082E2AtanShifted.lo = N3.frac (4168938314973753895079756791448379265222160563845759463898634397675954087561654708547596533258394717108121296056902614686585737143405060186481230621186946424455461246381071) (((5245208740234375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_300afe1bf770c147
  have hBridge21 : q11EdgeS004G011082E2AtanShifted.hi = N3.frac (4168938314990128117896696786914755193331316389417437118306141926880881741189904244513284028603729575924474741461569449833665336701202878116582971923774762786807028663145457) (((5245208740234375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ec84f1358ea73295
  have hInt22 : (((5245208740234375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5245208740234375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5245208740234374)
  have hInt23 : (((5245208740234375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5245208740234375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5245208740234374)
  have hInt24 : (4168938314973753895079756791448379265222160563845759463898634397675954087561654708547596533258394717108121296056902614686585737143405060186481230621186946424455461246381071 : Int) * ((5245208740234375 * 2 ^ 520 : Nat) : Int) = (4168938314973753895079756791448379265222160563845759463898634397675954087561654708547596533258394717108121296056902614686585737143405060186481230621186946424455461246381071 : Int) * ((5245208740234375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G011082E2AtanSeries.lo) = q11EdgeS004G011082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((5245208740234375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5245208740234375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5245208740234374)
  have hInt27 : (((5245208740234375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5245208740234375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5245208740234374)
  have hInt28 : (4168938314990128117896696786914755193331316389417437118306141926880881741189904244513284028603729575924474741461569449833665336701202878116582971923774762786807028663145457 : Int) * ((5245208740234375 * 2 ^ 520 : Nat) : Int) = (4168938314990128117896696786914755193331316389417437118306141926880881741189904244513284028603729575924474741461569449833665336701202878116582971923774762786807028663145457 : Int) * ((5245208740234375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G011082E2AtanSeries.hi) = q11EdgeS004G011082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G011082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_49da339ca17333ee : q11EdgeS004G011082E2AtanPositive.lo = N3.frac (4168938314973753895079756791448379265222160563845759463898634397675954087561654708547596533258394717108121296056902614686585737143405060186481230621186946424455461246381071) (((5245208740234375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G011082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_49929ce6e27b75ca : q11EdgeS004G011082E2AtanPositive.hi = N3.frac (4168938314990128117896696786914755193331316389417437118306141926880881741189904244513284028603729575924474741461569449833665336701202878116582971923774762786807028663145457) (((5245208740234375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G011082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082E2AtanPositive_exact : atanP q11EdgeS004G011082E2AtanMagnitude = q11EdgeS004G011082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G011082E2AtanMagnitude q11EdgeS004G011082E2AtanReduced q11EdgeS004G011082E2AtanShifted q11EdgeS004G011082E2AtanPositive
    q11EdgeS004G011082E2AtanReduced_exact q11EdgeS004G011082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G011082E2AtanMagnitude = N3.frac (882715467086025510409) (3743646532050000000000) := rfl
  have hInt5 : 0 < (3743646532050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3743646532049999999999 rfl
  have hInt6 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt7 : (882715467086025510409 : Int) * 1 ≤ (1 : Int) * 3743646532050000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2860931064963974489591 rfl
  have hBridge8 : q11EdgeS004G011082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G011082E2AtanShifted.lo = N3.frac (4168938314973753895079756791448379265222160563845759463898634397675954087561654708547596533258394717108121296056902614686585737143405060186481230621186946424455461246381071) (((5245208740234375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_300afe1bf770c147
  have hBridge10 : q11EdgeS004G011082E2AtanShifted.hi = N3.frac (4168938314990128117896696786914755193331316389417437118306141926880881741189904244513284028603729575924474741461569449833665336701202878116582971923774762786807028663145457) (((5245208740234375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ec84f1358ea73295
  have hBridge11 : q11EdgeS004G011082E2AtanPositive.lo = N3.frac (4168938314973753895079756791448379265222160563845759463898634397675954087561654708547596533258394717108121296056902614686585737143405060186481230621186946424455461246381071) (((5245208740234375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_49da339ca17333ee
  have hBridge12 : q11EdgeS004G011082E2AtanPositive.hi = N3.frac (4168938314990128117896696786914755193331316389417437118306141926880881741189904244513284028603729575924474741461569449833665336701202878116582971923774762786807028663145457) (((5245208740234375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_49929ce6e27b75ca
  have hInt13 : (((5245208740234375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5245208740234375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5245208740234374)
  have hInt14 : (((5245208740234375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5245208740234375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5245208740234374)
  have hInt15 : (4168938314973753895079756791448379265222160563845759463898634397675954087561654708547596533258394717108121296056902614686585737143405060186481230621186946424455461246381071 : Int) * ((5245208740234375 * 2 ^ 520 : Nat) : Int) = (4168938314973753895079756791448379265222160563845759463898634397675954087561654708547596533258394717108121296056902614686585737143405060186481230621186946424455461246381071 : Int) * ((5245208740234375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS004G011082E2AtanShifted.lo = q11EdgeS004G011082E2AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((5245208740234375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5245208740234375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5245208740234374)
  have hInt18 : (((5245208740234375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5245208740234375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5245208740234374)
  have hInt19 : (4168938314990128117896696786914755193331316389417437118306141926880881741189904244513284028603729575924474741461569449833665336701202878116582971923774762786807028663145457 : Int) * ((5245208740234375 * 2 ^ 520 : Nat) : Int) = (4168938314990128117896696786914755193331316389417437118306141926880881741189904244513284028603729575924474741461569449833665336701202878116582971923774762786807028663145457 : Int) * ((5245208740234375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS004G011082E2AtanShifted.hi = q11EdgeS004G011082E2AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS004G011082E2AtanValue_exact : atanI q11EdgeS004G011082E2AtanArgument = q11EdgeS004G011082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G011082E2AtanArgument q11EdgeS004G011082E2AtanMagnitude q11EdgeS004G011082E2AtanPositive q11EdgeS004G011082E2AtanValue
    q11EdgeS004G011082E2AtanMagnitude_exact q11EdgeS004G011082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G011082E2AtanArgument = N3.frac (882715467086025510409) (3743646532050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3743646532050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3743646532049999999999 rfl
  have hInt7 : (0 : Int) * 3743646532050000000000 ≤ (882715467086025510409 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 882715467086025510409 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G011082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G011082E2AtanPositive.lo = N3.frac (4168938314973753895079756791448379265222160563845759463898634397675954087561654708547596533258394717108121296056902614686585737143405060186481230621186946424455461246381071) (((5245208740234375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_49da339ca17333ee
  have hBridge10 : q11EdgeS004G011082E2AtanPositive.hi = N3.frac (4168938314990128117896696786914755193331316389417437118306141926880881741189904244513284028603729575924474741461569449833665336701202878116582971923774762786807028663145457) (((5245208740234375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_49929ce6e27b75ca
  have hInt11 : 0 < ((5245208740234375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 5245208740234375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5245208740234374)
  have hInt12 : (254603737273 : Int) * ((5245208740234375 * 2 ^ 520 : Nat) : Int) ≤ (4168938314973753895079756791448379265222160563845759463898634397675954087561654708547596533258394717108121296056902614686585737143405060186481230621186946424455461246381071 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 8703888208911840724673273886645518941999959766879284668881282000960725372096977322395841267443765121434864737100549009904719617304251549105109881291863209421337164404228096 rfl
  have hInt13 : (4168938314973753895079756791448379265222160563845759463898634397675954087561654708547596533258394717108121296056902614686585737143405060186481230621186946424455461246381071 : Int) * 1099511627776 < ((254603737273 : Int)+1) * ((5245208740234375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 9299760134516939560399269445906276395191571486357571673276820523568010508128732729462144240348707742895012025601031380645975293698118112688197020449704790578662835595771903 rfl
  have hBridge14 : (rdn q11EdgeS004G011082E2AtanPositive.lo) = N3.frac (254603737273) 1099511627776 := root129_rdn_cert (254603737273 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((5245208740234375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 5245208740234375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5245208740234374)
  have hInt16 : ((254603737275 : Int)-1) * ((5245208740234375 * 2 ^ 520 : Nat) : Int) < (4168938314990128117896696786914755193331316389417437118306141926880881741189904244513284028603729575924474741461569449833665336701202878116582971923774762786807028663145457 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 8703888248503674922153787544934399188356852074406612597809042997544949159020981360615409624615213662536166913926707501790553292528926456212183509304834143012950606329413631 rfl
  have hInt17 : (4168938314990128117896696786914755193331316389417437118306141926880881741189904244513284028603729575924474741461569449833665336701202878116582971923774762786807028663145457 : Int) * 1099511627776 ≤ (254603737275 : Int) * ((5245208740234375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 9299760094925105362918755787617396148834679178830243744349059526983786721204728691242575883177259201793709848774872888760141618473443205581123392436733856987049393670586368 rfl
  have hBridge18 : (rup q11EdgeS004G011082E2AtanPositive.hi) = N3.frac (254603737275) 1099511627776 := root129_rup_cert (254603737275 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G011082E2AtanValue.lo = N3.frac (254603737273) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G011082E2AtanValue.hi = N3.frac (254603737275) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (254603737273 : Int) * 1099511627776 = (254603737273 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G011082E2AtanPositive.lo) = q11EdgeS004G011082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (254603737275 : Int) * 1099511627776 = (254603737275 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G011082E2AtanPositive.hi) = q11EdgeS004G011082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G011082E2 : EV := ⟨⟨((-33479368245 : Rat) / 549755813888), ((-8369842061 : Rat) / 137438953472)⟩, ⟨((-800198252489 : Rat) / 2199023255552), ((-800198252487 : Rat) / 2199023255552)⟩, ⟨((254603737273 : Rat) / 1099511627776), ((254603737275 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G011082E2AtU_exact : edge q11EdgeS004G011082E2U q11EdgeS004G011082Y = q11EdgeS004G011082E2 := by
  refine q11Edge082_exact q11EdgeS004G011082E2U q11EdgeS004G011082Y q11EdgeS004G011082E2LogArgument q11EdgeS004G011082E2AtanArgument q11EdgeS004G011082E2LogValue q11EdgeS004G011082E2AtanValue q11EdgeS004G011082E2
    q11EdgeS004G011082E2LogArgument_exact q11EdgeS004G011082E2AtanArgument_exact q11EdgeS004G011082E2LogValue_exact q11EdgeS004G011082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G011082E2U = N3.frac (882715467086025510409) (5534501224497244205000) := rfl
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
  have hInt17 : 0 < (5534501224497244205000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5534501224497244204999 rfl
  have hInt18 : (0 : Int) * 5534501224497244205000 ≤ (882715467086025510409 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 882715467086025510409 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G011082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1106900244899448841 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1106900244899448840 rfl
  have hInt22 : (0 : Int) * 1106900244899448841 ≤ (748729306410000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 748729306410000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G011082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G011082E2LogValue.lo = N3.frac (-800198252489) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G011082E2LogValue.hi = N3.frac (-800198252487) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-800198252489 : Int) * (2199023255552 : Int) = (-800198252489 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082E2LogValue.lo) = N3.frac (-800198252489) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-800198252487 : Int) * (2199023255552 : Int) = (-800198252487 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082E2LogValue.hi) = N3.frac (-800198252487) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G011082E2AtanValue.lo = N3.frac (254603737273) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G011082E2AtanValue.hi = N3.frac (254603737275) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-800198252489 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2999221508041 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082E2LogValue.lo) - (1 : Rat)) = N3.frac (-2999221508041) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5534501224497244205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (12170496900550460366131466076160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (882715467086025510409 : Int) * (-2999221508041 : Int) * (12170496900550460366131466076160000 : Int) = (-2647459214364865131205877722698769 : Int) * 5534501224497244205000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G011082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082E2LogValue.lo) - (1 : Rat))) = N3.frac (-2647459214364865131205877722698769) (12170496900550460366131466076160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1106900244899448841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (9508200703555047161040207872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (748729306410000000 : Int) * (254603737273 : Int) * (9508200703555047161040207872 : Int) = (1489291247014118397030703125 : Int) * 1106900244899448841 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G011082Y * q11EdgeS004G011082E2AtanValue.lo) = N3.frac (1489291247014118397030703125) (9508200703555047161040207872) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (12170496900550460366131466076160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (9508200703555047161040207872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (12170496900550460366131466076160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2647459214364865131205877722698769 : Int) * 9508200703555047161040207872 + (1489291247014118397030703125 : Int) * 12170496900550460366131466076160000) * (12170496900550460366131466076160000 : Int) = (-741166418186793583006577722698769 : Int) * 12170496900550460366131466076160000 * 9508200703555047161040207872 := rfl
  have hBridge57 : ((q11EdgeS004G011082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS004G011082Y * q11EdgeS004G011082E2AtanValue.lo)) = N3.frac (-741166418186793583006577722698769) (12170496900550460366131466076160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-800198252487 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2999221508039 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082E2LogValue.hi) - (1 : Rat)) = N3.frac (-2999221508039) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5534501224497244205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (12170496900550460366131466076160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (882715467086025510409 : Int) * (-2999221508039 : Int) * (12170496900550460366131466076160000 : Int) = (-2647459214363099700271705671677951 : Int) * 5534501224497244205000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G011082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082E2LogValue.hi) - (1 : Rat))) = N3.frac (-2647459214363099700271705671677951) (12170496900550460366131466076160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1106900244899448841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (9508200703555047161040207872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (748729306410000000 : Int) * (254603737275 : Int) * (9508200703555047161040207872 : Int) = (1489291247025817292443359375 : Int) * 1106900244899448841 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G011082Y * q11EdgeS004G011082E2AtanValue.hi) = N3.frac (1489291247025817292443359375) (9508200703555047161040207872) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (12170496900550460366131466076160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (9508200703555047161040207872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (12170496900550460366131466076160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2647459214363099700271705671677951 : Int) * 9508200703555047161040207872 + (1489291247025817292443359375 : Int) * 12170496900550460366131466076160000) * (12170496900550460366131466076160000 : Int) = (-741166418170053565944205671677951 : Int) * 12170496900550460366131466076160000 * 9508200703555047161040207872 := rfl
  have hBridge77 : ((q11EdgeS004G011082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS004G011082Y * q11EdgeS004G011082E2AtanValue.hi)) = N3.frac (-741166418170053565944205671677951) (12170496900550460366131466076160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (12170496900550460366131466076160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-66958736490 : Int) * 12170496900550460366131466076160000 ≤ (-741166418186793583006577722698769 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2851068726312113691389064176992256 rfl
  have hInt80 : (-741166418186793583006577722698769 : Int) * 1099511627776 < ((-66958736490 : Int)+1) * 12170496900550460366131466076160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9319428174238346674742401899167743 rfl
  have hBridge81 : (rdn ((q11EdgeS004G011082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS004G011082Y * q11EdgeS004G011082E2AtanValue.lo))) = N3.frac (-66958736490) 1099511627776 := root129_rdn_cert (-66958736490 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (12170496900550460366131466076160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-66958736488 : Int)-1) * 12170496900550460366131466076160000 < (-741166418170053565944205671677951 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9086415235008360862884919743873023 rfl
  have hInt84 : (-741166418170053565944205671677951 : Int) * 1099511627776 ≤ (-66958736488 : Int) * 12170496900550460366131466076160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3084081665542099503246546332286976 rfl
  have hBridge85 : (rup ((q11EdgeS004G011082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS004G011082Y * q11EdgeS004G011082E2AtanValue.hi))) = N3.frac (-66958736488) 1099511627776 := root129_rup_cert (-66958736488 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G011082E2.g.lo = N3.frac (-33479368245) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-66958736490 : Int) * 549755813888 = (-33479368245 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G011082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS004G011082Y * q11EdgeS004G011082E2AtanValue.lo))) = q11EdgeS004G011082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G011082E2.g.hi = N3.frac (-8369842061) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-66958736488 : Int) * 137438953472 = (-8369842061 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G011082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS004G011082Y * q11EdgeS004G011082E2AtanValue.hi))) = q11EdgeS004G011082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G011082E2.l.lo = N3.frac (-800198252489) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-800198252489 : Int) * 2199023255552 = (-800198252489 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082E2LogValue.lo) = q11EdgeS004G011082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G011082E2.l.hi = N3.frac (-800198252487) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-800198252487 : Int) * 2199023255552 = (-800198252487 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082E2LogValue.hi) = q11EdgeS004G011082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G011082E2.a.lo = N3.frac (254603737273) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (254603737273 : Int) * 1099511627776 = (254603737273 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G011082E2AtanValue.lo = q11EdgeS004G011082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G011082E2.a.hi = N3.frac (254603737275) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (254603737275 : Int) * 1099511627776 = (254603737275 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G011082E2AtanValue.hi = q11EdgeS004G011082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G011082E2_exact : edge (q11EdgeS004G011082X - 2) q11EdgeS004G011082Y = q11EdgeS004G011082E2 := by
  rw [q11EdgeS004G011082E2U_exact]
  exact q11EdgeS004G011082E2AtU_exact

end Li2Lean.P0.Q11Data
end
