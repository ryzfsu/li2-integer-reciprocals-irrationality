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
def q11EdgeS003G026082E0U : Rat := ((750736794241190338009 : Rat) / 320910158181156205000)
def q11EdgeS003G026082E0LogArgument : Rat := ((577388143764352250334635035440895670084081 : Rat) / 102983329623854696771278350610002025000000)
def q11EdgeS003G026082E0AtanArgument : Rat := ((750736794241190338009 : Rat) / 117398507387500000000)
theorem q11EdgeS003G026082E0U_exact : q11EdgeS003G026082X = q11EdgeS003G026082E0U := by
  have hBridge1 : q11EdgeS003G026082X = N3.frac (750736794241190338009) (320910158181156205000) := rfl
  have hBridge2 : q11EdgeS003G026082E0U = N3.frac (750736794241190338009) (320910158181156205000) := rfl
  have hInt3 : (320910158181156205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (320910158181156205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (750736794241190338009 : Int) * 320910158181156205000 = (750736794241190338009 : Int) * 320910158181156205000 := rfl
  have hBridge6 : q11EdgeS003G026082X = q11EdgeS003G026082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS003G026082E0LogArgument_exact : q11EdgeS003G026082E0U ^ 2 + q11EdgeS003G026082Y ^ 2 = q11EdgeS003G026082E0LogArgument := by
  have hBridge1 : q11EdgeS003G026082E0U = N3.frac (750736794241190338009) (320910158181156205000) := rfl
  have hInt2 : (320910158181156205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (320910158181156205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (102983329623854696771278350610002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (750736794241190338009 : Int) * (750736794241190338009 : Int) * (102983329623854696771278350610002025000000 : Int) = (563605734227539358259478785440895670084081 : Int) * 320910158181156205000 * 320910158181156205000 := rfl
  have hBridge6 : (q11EdgeS003G026082E0U * q11EdgeS003G026082E0U) = N3.frac (563605734227539358259478785440895670084081) (102983329623854696771278350610002025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082E0U ^ 2) = (q11EdgeS003G026082E0U * q11EdgeS003G026082E0U) := pow_two q11EdgeS003G026082E0U
  have hBridge8 : (q11EdgeS003G026082E0U ^ 2) = N3.frac (563605734227539358259478785440895670084081) (102983329623854696771278350610002025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((563605734227539358259478785440895670084081 : Int) * 4119333184954187870851134024400081 + (551296381472515683006250000000000 : Int) * 102983329623854696771278350610002025000000) * (102983329623854696771278350610002025000000 : Int) = (577388143764352250334635035440895670084081 : Int) * 102983329623854696771278350610002025000000 * 4119333184954187870851134024400081 := rfl
  have hBridge21 : ((q11EdgeS003G026082E0U ^ 2) + (q11EdgeS003G026082Y ^ 2)) = N3.frac (577388143764352250334635035440895670084081) (102983329623854696771278350610002025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G026082E0LogArgument = N3.frac (577388143764352250334635035440895670084081) (102983329623854696771278350610002025000000) := rfl
  have hInt23 : (102983329623854696771278350610002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (102983329623854696771278350610002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (577388143764352250334635035440895670084081 : Int) * 102983329623854696771278350610002025000000 = (577388143764352250334635035440895670084081 : Int) * 102983329623854696771278350610002025000000 := rfl
  have hBridge26 : ((q11EdgeS003G026082E0U ^ 2) + (q11EdgeS003G026082Y ^ 2)) = q11EdgeS003G026082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G026082E0AtanArgument_exact : q11EdgeS003G026082E0U / q11EdgeS003G026082Y = q11EdgeS003G026082E0AtanArgument := by
  have hBridge1 : q11EdgeS003G026082E0U = N3.frac (750736794241190338009) (320910158181156205000) := rfl
  have hBridge2 : q11EdgeS003G026082Y = N3.frac (23479701477500000) (64182031636231241) := rfl
  have hInt3 : (320910158181156205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (64182031636231241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (117398507387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (23479701477500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (750736794241190338009 : Int) * 64182031636231241 * (117398507387500000000 : Int) = (750736794241190338009 : Int) * 320910158181156205000 * (23479701477500000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G026082E0U / q11EdgeS003G026082Y) = N3.frac (750736794241190338009) (117398507387500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G026082E0AtanArgument = N3.frac (750736794241190338009) (117398507387500000000) := rfl
  have hInt10 : (117398507387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (117398507387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (750736794241190338009 : Int) * 117398507387500000000 = (750736794241190338009 : Int) * 117398507387500000000 := rfl
  have hBridge13 : (q11EdgeS003G026082E0U / q11EdgeS003G026082Y) = q11EdgeS003G026082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G026082E0LogK : Int := 3
def q11EdgeS003G026082E0LogDown : Rat := ((770567649307 : Rat) / 1099511627776)
def q11EdgeS003G026082E0LogUp : Rat := ((192641912327 : Rat) / 274877906944)
def q11EdgeS003G026082E0LogY : Rat := ((-328943978469 : Rat) / 1870079277083)
theorem q11EdgeS003G026082E0LogK_exact : logRed q11EdgeS003G026082E0LogArgument = q11EdgeS003G026082E0LogK := by
  have hBridge1 : q11EdgeS003G026082E0LogArgument = N3.frac (577388143764352250334635035440895670084081) (102983329623854696771278350610002025000000) := rfl
  have hInt2 : (102983329623854696771278350610002025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-6396556683431820025509921255451233789679 : Int) * 577388143764352250334635035440895670084081 + (35863046994303608296525007199636394112088 : Int) * 102983329623854696771278350610002025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G026082E0LogArgument.num = (577388143764352250334635035440895670084081 : Int) ∧ q11EdgeS003G026082E0LogArgument.den = (102983329623854696771278350610002025000000 : Nat) := N3.canonical hInt2 (-6396556683431820025509921255451233789679) (35863046994303608296525007199636394112088) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 577388143764352250334635035440895670084081 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (577388143764352250334635035440895670084081 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 577388143764352250334635035440895670084081 = 138 := N3.log2 hInt5 hInt6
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
  have hInt21 : (577388143764352250334635035440895670084081 : Int) * 1 * (411933318495418787085113402440008100000000 : Int) = (577388143764352250334635035440895670084081 : Int) * 102983329623854696771278350610002025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G026082E0LogArgument / pow2z (2 : Int)) = N3.frac (577388143764352250334635035440895670084081) (411933318495418787085113402440008100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (411933318495418787085113402440008100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 411933318495418787085113402440008099999999 rfl
  have hInt41 : (4 : Int) * 411933318495418787085113402440008100000000 < (577388143764352250334635035440895670084081 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 84431157311381602663451496562654610252242 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G026082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (138 : Int) - 136 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G026082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G026082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 577388143764352250334635035440895670084081 : Int) - (Nat.log2 102983329623854696771278350610002025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G026082E0LogArgument (2) he hBridge42
theorem q11EdgeS003G026082E0LogDown_exact : rdn (q11EdgeS003G026082E0LogArgument / pow2z q11EdgeS003G026082E0LogK) = q11EdgeS003G026082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G026082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G026082E0LogK]
  have hBridge8 : pow2z q11EdgeS003G026082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082E0LogArgument = N3.frac (577388143764352250334635035440895670084081) (102983329623854696771278350610002025000000) := rfl
  have hInt10 : (102983329623854696771278350610002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (823866636990837574170226804880016200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (577388143764352250334635035440895670084081 : Int) * 1 * (823866636990837574170226804880016200000000 : Int) = (577388143764352250334635035440895670084081 : Int) * 102983329623854696771278350610002025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G026082E0LogArgument / pow2z q11EdgeS003G026082E0LogK) = N3.frac (577388143764352250334635035440895670084081) (823866636990837574170226804880016200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (823866636990837574170226804880016200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (770567649307 : Int) * 823866636990837574170226804880016200000000 ≤ (577388143764352250334635035440895670084081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 412845302281278425063208639459393695033856 rfl
  have hInt18 : (577388143764352250334635035440895670084081 : Int) * 1099511627776 < ((770567649307 : Int)+1) * 823866636990837574170226804880016200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 411021334709559149107018165420622504966143 rfl
  have hBridge19 : (rdn (q11EdgeS003G026082E0LogArgument / pow2z q11EdgeS003G026082E0LogK)) = N3.frac (770567649307) 1099511627776 := root129_rdn_cert (770567649307 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G026082E0LogDown = N3.frac (770567649307) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (770567649307 : Int) * 1099511627776 = (770567649307 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G026082E0LogArgument / pow2z q11EdgeS003G026082E0LogK)) = q11EdgeS003G026082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G026082E0LogUp_exact : rup (q11EdgeS003G026082E0LogArgument / pow2z q11EdgeS003G026082E0LogK) = q11EdgeS003G026082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G026082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G026082E0LogK]
  have hBridge8 : pow2z q11EdgeS003G026082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082E0LogArgument = N3.frac (577388143764352250334635035440895670084081) (102983329623854696771278350610002025000000) := rfl
  have hInt10 : (102983329623854696771278350610002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (823866636990837574170226804880016200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (577388143764352250334635035440895670084081 : Int) * 1 * (823866636990837574170226804880016200000000 : Int) = (577388143764352250334635035440895670084081 : Int) * 102983329623854696771278350610002025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G026082E0LogArgument / pow2z q11EdgeS003G026082E0LogK) = N3.frac (577388143764352250334635035440895670084081) (823866636990837574170226804880016200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (823866636990837574170226804880016200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((770567649308 : Int)-1) * 823866636990837574170226804880016200000000 < (577388143764352250334635035440895670084081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 412845302281278425063208639459393695033855 rfl
  have hInt18 : (577388143764352250334635035440895670084081 : Int) * 1099511627776 ≤ (770567649308 : Int) * 823866636990837574170226804880016200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 411021334709559149107018165420622504966144 rfl
  have hBridge19 : (rup (q11EdgeS003G026082E0LogArgument / pow2z q11EdgeS003G026082E0LogK)) = N3.frac (770567649308) 1099511627776 := root129_rup_cert (770567649308 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G026082E0LogUp = N3.frac (192641912327) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (770567649308 : Int) * 274877906944 = (192641912327 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G026082E0LogArgument / pow2z q11EdgeS003G026082E0LogK)) = q11EdgeS003G026082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G026082E0LogY_exact : logCoordinate q11EdgeS003G026082E0LogDown = q11EdgeS003G026082E0LogY := by
  have hBridge1 : q11EdgeS003G026082E0LogDown = N3.frac (770567649307) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((770567649307 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-328943978469 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G026082E0LogDown - (1 : Rat)) = N3.frac (-328943978469) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((770567649307 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1870079277083 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G026082E0LogDown + (1 : Rat)) = N3.frac (1870079277083) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1870079277083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1870079277083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-328943978469 : Int) * 1099511627776 * (1870079277083 : Int) = (-328943978469 : Int) * 1099511627776 * (1870079277083 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G026082E0LogDown - (1 : Rat)) / (q11EdgeS003G026082E0LogDown + (1 : Rat))) = N3.frac (-328943978469) (1870079277083) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G026082E0LogDown = ((q11EdgeS003G026082E0LogDown - (1 : Rat)) / (q11EdgeS003G026082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G026082E0LogDown = N3.frac (-328943978469) (1870079277083) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G026082E0LogY = N3.frac (-328943978469) (1870079277083) := rfl
  have hInt23 : (1870079277083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1870079277083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-328943978469 : Int) * 1870079277083 = (-328943978469 : Int) * 1870079277083 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G026082E0LogDown = q11EdgeS003G026082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G026082E0LogH0 : Rat := ((203517230397265189532981481731776854291152624416449207406374677134891524910928475413304384439244754266147894495928826555412908 : Rat) / 201400667908033594562359614251448124042126144314470889660048360461898783992151141121144748602640103781630402103692861407927865)
def q11EdgeS003G026082E0LogH1 : Rat := ((58682481194465183101091921036462550470415655012339080044356066543918952811021807588100188684118946689 : Rat) / 172767530586049919633819279243623706578674521267025571993553135401474644066212409380572779695894552355)
def q11EdgeS003G026082E0LogH2 : Rat := ((3368029857382941300296122792598994464280181562324192761112501337684849819488 : Rat) / 16467240779752853961642602316976491952282603967350186915532725779051325157065)
def q11EdgeS003G026082E0LogH3 : Rat := ((137853691666661237855574188929111185291648792246215 : Rat) / 941739520077105107638642531691407465594996939982717)
def q11EdgeS003G026082E0LogH4 : Rat := ((39442998797067160199133428 : Rat) / 346222453754952313009900011)
def q11EdgeS003G026082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G026082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G026082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G026082E0LogP1 : Rat := ((108204140971013935583961 : Rat) / 3497196502575275888988889)
def q11EdgeS003G026082E0LogP2 : Rat := ((11708136123275056598623858695332762334080449521 : Rat) / 12230383377624741657644708203784512540194765454321)
def q11EdgeS003G026082E0LogP3 : Rat := ((1266868811590674818119472487471297505211586567253674061327028517732681 : Rat) / 42772053973384036264006759264874005070863906408701784196188898127406039369)
def q11EdgeS003G026082E0LogP4 : Rat := ((137080451481138271325510680293392858883173305892648006349193876413351538886760756153429129441 : Rat) / 149582277563679584098544830513959919115735516248506988739007043637640384472911176952876865537571041)
def q11EdgeS003G026082E0LogP5 : Rat := ((14832672496435321554189831868220299595326024814930714157784658187985340232632274582287766238080466386242388192495801 : Rat) / 523118617942944401460674322731034088421106868349275038078047689511425412966626340574401944422441828004234810658942497163449)
def q11EdgeS003G026082E0LogP6 : Rat := ((1604956585781168730386211473060422037709843499252462420468613528087358672519076929136494596048433010668272218411321054785516451264975447761 : Rat) / 1829448601102077124352520252880089765172992633665151517699653424370167984280787123221265798417445635145722255174529541414773532929749591695177918161)
theorem q11EdgeS003G026082E0LogH6_exact : hsum (q11EdgeS003G026082E0LogY ^ 2) 6 0 = q11EdgeS003G026082E0LogH6 := by
  have hBridge1 : q11EdgeS003G026082E0LogY = N3.frac (-328943978469) (1870079277083) := rfl
  have hInt2 : (1870079277083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1870079277083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3497196502575275888988889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-328943978469 : Int) * (-328943978469 : Int) * (3497196502575275888988889 : Int) = (108204140971013935583961 : Int) * 1870079277083 * 1870079277083 := rfl
  have hBridge6 : (q11EdgeS003G026082E0LogY * q11EdgeS003G026082E0LogY) = N3.frac (108204140971013935583961) (3497196502575275888988889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082E0LogY ^ 2) = (q11EdgeS003G026082E0LogY * q11EdgeS003G026082E0LogY) := pow_two q11EdgeS003G026082E0LogY
  have hBridge8 : (q11EdgeS003G026082E0LogY ^ 2) = N3.frac (108204140971013935583961) (3497196502575275888988889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G026082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G026082E0LogH5_exact : hsum (q11EdgeS003G026082E0LogY ^ 2) 5 1 = q11EdgeS003G026082E0LogH5 := by
  have hBridge1 : q11EdgeS003G026082E0LogY = N3.frac (-328943978469) (1870079277083) := rfl
  have hInt2 : (1870079277083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1870079277083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3497196502575275888988889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-328943978469 : Int) * (-328943978469 : Int) * (3497196502575275888988889 : Int) = (108204140971013935583961 : Int) * 1870079277083 * 1870079277083 := rfl
  have hBridge6 : (q11EdgeS003G026082E0LogY * q11EdgeS003G026082E0LogY) = N3.frac (108204140971013935583961) (3497196502575275888988889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082E0LogY ^ 2) = (q11EdgeS003G026082E0LogY * q11EdgeS003G026082E0LogY) := pow_two q11EdgeS003G026082E0LogY
  have hBridge8 : (q11EdgeS003G026082E0LogY ^ 2) = N3.frac (108204140971013935583961) (3497196502575275888988889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G026082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3497196502575275888988889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (108204140971013935583961 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3497196502575275888988889 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G026082E0LogY ^ 2) * q11EdgeS003G026082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G026082E0LogY ^ 2) * q11EdgeS003G026082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G026082E0LogY ^ 2) * q11EdgeS003G026082E0LogH6)) = q11EdgeS003G026082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G026082E0LogY ^ 2) 5 0 q11EdgeS003G026082E0LogH6 q11EdgeS003G026082E0LogH5 q11EdgeS003G026082E0LogH6_exact hBridge32
theorem q11EdgeS003G026082E0LogH4_exact : hsum (q11EdgeS003G026082E0LogY ^ 2) 4 2 = q11EdgeS003G026082E0LogH4 := by
  have hBridge1 : q11EdgeS003G026082E0LogY = N3.frac (-328943978469) (1870079277083) := rfl
  have hInt2 : (1870079277083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1870079277083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3497196502575275888988889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-328943978469 : Int) * (-328943978469 : Int) * (3497196502575275888988889 : Int) = (108204140971013935583961 : Int) * 1870079277083 * 1870079277083 := rfl
  have hBridge6 : (q11EdgeS003G026082E0LogY * q11EdgeS003G026082E0LogY) = N3.frac (108204140971013935583961) (3497196502575275888988889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082E0LogY ^ 2) = (q11EdgeS003G026082E0LogY * q11EdgeS003G026082E0LogY) := pow_two q11EdgeS003G026082E0LogY
  have hBridge8 : (q11EdgeS003G026082E0LogY ^ 2) = N3.frac (108204140971013935583961) (3497196502575275888988889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082E0LogH4 = N3.frac (39442998797067160199133428) (346222453754952313009900011) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G026082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3497196502575275888988889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (38469161528328034778877779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (108204140971013935583961 : Int) * (1 : Int) * (38469161528328034778877779 : Int) = (108204140971013935583961 : Int) * 3497196502575275888988889 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G026082E0LogY ^ 2) * q11EdgeS003G026082E0LogH5) = N3.frac (108204140971013935583961) (38469161528328034778877779) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (38469161528328034778877779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (346222453754952313009900011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 38469161528328034778877779 + (108204140971013935583961 : Int) * 9) * (346222453754952313009900011 : Int) = (39442998797067160199133428 : Int) * 9 * 38469161528328034778877779 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G026082E0LogY ^ 2) * q11EdgeS003G026082E0LogH5)) = N3.frac (39442998797067160199133428) (346222453754952313009900011) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (346222453754952313009900011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (346222453754952313009900011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (39442998797067160199133428 : Int) * 346222453754952313009900011 = (39442998797067160199133428 : Int) * 346222453754952313009900011 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G026082E0LogY ^ 2) * q11EdgeS003G026082E0LogH5)) = q11EdgeS003G026082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G026082E0LogY ^ 2) 4 1 q11EdgeS003G026082E0LogH5 q11EdgeS003G026082E0LogH4 q11EdgeS003G026082E0LogH5_exact hBridge32
theorem q11EdgeS003G026082E0LogH3_exact : hsum (q11EdgeS003G026082E0LogY ^ 2) 3 3 = q11EdgeS003G026082E0LogH3 := by
  have hBridge1 : q11EdgeS003G026082E0LogY = N3.frac (-328943978469) (1870079277083) := rfl
  have hInt2 : (1870079277083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1870079277083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3497196502575275888988889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-328943978469 : Int) * (-328943978469 : Int) * (3497196502575275888988889 : Int) = (108204140971013935583961 : Int) * 1870079277083 * 1870079277083 := rfl
  have hBridge6 : (q11EdgeS003G026082E0LogY * q11EdgeS003G026082E0LogY) = N3.frac (108204140971013935583961) (3497196502575275888988889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082E0LogY ^ 2) = (q11EdgeS003G026082E0LogY * q11EdgeS003G026082E0LogY) := pow_two q11EdgeS003G026082E0LogY
  have hBridge8 : (q11EdgeS003G026082E0LogY ^ 2) = N3.frac (108204140971013935583961) (3497196502575275888988889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082E0LogH3 = N3.frac (137853691666661237855574188929111185291648792246215) (941739520077105107638642531691407465594996939982717) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G026082E0LogH4 = N3.frac (39442998797067160199133428) (346222453754952313009900011) := rfl
  have hInt19 : (3497196502575275888988889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (346222453754952313009900011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (134534217153872158234091790241629637942142419997531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (108204140971013935583961 : Int) * (39442998797067160199133428 : Int) * (134534217153872158234091790241629637942142419997531 : Int) = (474210644684154231640342669640221049929481749812 : Int) * 3497196502575275888988889 * 346222453754952313009900011 := rfl
  have hBridge23 : ((q11EdgeS003G026082E0LogY ^ 2) * q11EdgeS003G026082E0LogH4) = N3.frac (474210644684154231640342669640221049929481749812) (134534217153872158234091790241629637942142419997531) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (134534217153872158234091790241629637942142419997531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (941739520077105107638642531691407465594996939982717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 134534217153872158234091790241629637942142419997531 + (474210644684154231640342669640221049929481749812 : Int) * 7) * (941739520077105107638642531691407465594996939982717 : Int) = (137853691666661237855574188929111185291648792246215 : Int) * 7 * 134534217153872158234091790241629637942142419997531 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G026082E0LogY ^ 2) * q11EdgeS003G026082E0LogH4)) = N3.frac (137853691666661237855574188929111185291648792246215) (941739520077105107638642531691407465594996939982717) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (941739520077105107638642531691407465594996939982717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (941739520077105107638642531691407465594996939982717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (137853691666661237855574188929111185291648792246215 : Int) * 941739520077105107638642531691407465594996939982717 = (137853691666661237855574188929111185291648792246215 : Int) * 941739520077105107638642531691407465594996939982717 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G026082E0LogY ^ 2) * q11EdgeS003G026082E0LogH4)) = q11EdgeS003G026082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G026082E0LogY ^ 2) 3 2 q11EdgeS003G026082E0LogH4 q11EdgeS003G026082E0LogH3 q11EdgeS003G026082E0LogH4_exact hBridge32
theorem q11EdgeS003G026082E0LogH2_exact : hsum (q11EdgeS003G026082E0LogY ^ 2) 2 4 = q11EdgeS003G026082E0LogH2 := by
  have hBridge1 : q11EdgeS003G026082E0LogY = N3.frac (-328943978469) (1870079277083) := rfl
  have hInt2 : (1870079277083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1870079277083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3497196502575275888988889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-328943978469 : Int) * (-328943978469 : Int) * (3497196502575275888988889 : Int) = (108204140971013935583961 : Int) * 1870079277083 * 1870079277083 := rfl
  have hBridge6 : (q11EdgeS003G026082E0LogY * q11EdgeS003G026082E0LogY) = N3.frac (108204140971013935583961) (3497196502575275888988889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082E0LogY ^ 2) = (q11EdgeS003G026082E0LogY * q11EdgeS003G026082E0LogY) := pow_two q11EdgeS003G026082E0LogY
  have hBridge8 : (q11EdgeS003G026082E0LogY ^ 2) = N3.frac (108204140971013935583961) (3497196502575275888988889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082E0LogH2 = N3.frac (3368029857382941300296122792598994464280181562324192761112501337684849819488) (16467240779752853961642602316976491952282603967350186915532725779051325157065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G026082E0LogH3 = N3.frac (137853691666661237855574188929111185291648792246215) (941739520077105107638642531691407465594996939982717) := rfl
  have hInt19 : (3497196502575275888988889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (941739520077105107638642531691407465594996939982717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3293448155950570792328520463395298390456520793470037383106545155810265031413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (108204140971013935583961 : Int) * (137853691666661237855574188929111185291648792246215 : Int) * (3293448155950570792328520463395298390456520793470037383106545155810265031413 : Int) = (14916340286474101593520465840739214764732153770831075601191236374916957615 : Int) * 3497196502575275888988889 * 941739520077105107638642531691407465594996939982717 := rfl
  have hBridge23 : ((q11EdgeS003G026082E0LogY ^ 2) * q11EdgeS003G026082E0LogH3) = N3.frac (14916340286474101593520465840739214764732153770831075601191236374916957615) (3293448155950570792328520463395298390456520793470037383106545155810265031413) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3293448155950570792328520463395298390456520793470037383106545155810265031413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16467240779752853961642602316976491952282603967350186915532725779051325157065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3293448155950570792328520463395298390456520793470037383106545155810265031413 + (14916340286474101593520465840739214764732153770831075601191236374916957615 : Int) * 5) * (16467240779752853961642602316976491952282603967350186915532725779051325157065 : Int) = (3368029857382941300296122792598994464280181562324192761112501337684849819488 : Int) * 5 * 3293448155950570792328520463395298390456520793470037383106545155810265031413 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G026082E0LogY ^ 2) * q11EdgeS003G026082E0LogH3)) = N3.frac (3368029857382941300296122792598994464280181562324192761112501337684849819488) (16467240779752853961642602316976491952282603967350186915532725779051325157065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16467240779752853961642602316976491952282603967350186915532725779051325157065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16467240779752853961642602316976491952282603967350186915532725779051325157065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3368029857382941300296122792598994464280181562324192761112501337684849819488 : Int) * 16467240779752853961642602316976491952282603967350186915532725779051325157065 = (3368029857382941300296122792598994464280181562324192761112501337684849819488 : Int) * 16467240779752853961642602316976491952282603967350186915532725779051325157065 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G026082E0LogY ^ 2) * q11EdgeS003G026082E0LogH3)) = q11EdgeS003G026082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G026082E0LogY ^ 2) 2 3 q11EdgeS003G026082E0LogH3 q11EdgeS003G026082E0LogH2 q11EdgeS003G026082E0LogH3_exact hBridge32
theorem q11EdgeS003G026082E0LogH1_exact : hsum (q11EdgeS003G026082E0LogY ^ 2) 1 5 = q11EdgeS003G026082E0LogH1 := by
  have hBridge1 : q11EdgeS003G026082E0LogY = N3.frac (-328943978469) (1870079277083) := rfl
  have hInt2 : (1870079277083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1870079277083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3497196502575275888988889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-328943978469 : Int) * (-328943978469 : Int) * (3497196502575275888988889 : Int) = (108204140971013935583961 : Int) * 1870079277083 * 1870079277083 := rfl
  have hBridge6 : (q11EdgeS003G026082E0LogY * q11EdgeS003G026082E0LogY) = N3.frac (108204140971013935583961) (3497196502575275888988889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082E0LogY ^ 2) = (q11EdgeS003G026082E0LogY * q11EdgeS003G026082E0LogY) := pow_two q11EdgeS003G026082E0LogY
  have hBridge8 : (q11EdgeS003G026082E0LogY ^ 2) = N3.frac (108204140971013935583961) (3497196502575275888988889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082E0LogH1 = N3.frac (58682481194465183101091921036462550470415655012339080044356066543918952811021807588100188684118946689) (172767530586049919633819279243623706578674521267025571993553135401474644066212409380572779695894552355) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G026082E0LogH2 = N3.frac (3368029857382941300296122792598994464280181562324192761112501337684849819488) (16467240779752853961642602316976491952282603967350186915532725779051325157065) := rfl
  have hInt19 : (3497196502575275888988889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16467240779752853961642602316976491952282603967350186915532725779051325157065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (57589176862016639877939759747874568859558173755675190664517711800491548022070803126857593231964850785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (108204140971013935583961 : Int) * (3368029857382941300296122792598994464280181562324192761112501337684849819488 : Int) * (57589176862016639877939759747874568859558173755675190664517711800491548022070803126857593231964850785 : Int) = (364434777482847741050720429529327203619160418887963126612784914475801596317001487080865150718031968 : Int) * 3497196502575275888988889 * 16467240779752853961642602316976491952282603967350186915532725779051325157065 := rfl
  have hBridge23 : ((q11EdgeS003G026082E0LogY ^ 2) * q11EdgeS003G026082E0LogH2) = N3.frac (364434777482847741050720429529327203619160418887963126612784914475801596317001487080865150718031968) (57589176862016639877939759747874568859558173755675190664517711800491548022070803126857593231964850785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (57589176862016639877939759747874568859558173755675190664517711800491548022070803126857593231964850785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (172767530586049919633819279243623706578674521267025571993553135401474644066212409380572779695894552355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 57589176862016639877939759747874568859558173755675190664517711800491548022070803126857593231964850785 + (364434777482847741050720429529327203619160418887963126612784914475801596317001487080865150718031968 : Int) * 3) * (172767530586049919633819279243623706578674521267025571993553135401474644066212409380572779695894552355 : Int) = (58682481194465183101091921036462550470415655012339080044356066543918952811021807588100188684118946689 : Int) * 3 * 57589176862016639877939759747874568859558173755675190664517711800491548022070803126857593231964850785 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G026082E0LogY ^ 2) * q11EdgeS003G026082E0LogH2)) = N3.frac (58682481194465183101091921036462550470415655012339080044356066543918952811021807588100188684118946689) (172767530586049919633819279243623706578674521267025571993553135401474644066212409380572779695894552355) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (172767530586049919633819279243623706578674521267025571993553135401474644066212409380572779695894552355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (172767530586049919633819279243623706578674521267025571993553135401474644066212409380572779695894552355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (58682481194465183101091921036462550470415655012339080044356066543918952811021807588100188684118946689 : Int) * 172767530586049919633819279243623706578674521267025571993553135401474644066212409380572779695894552355 = (58682481194465183101091921036462550470415655012339080044356066543918952811021807588100188684118946689 : Int) * 172767530586049919633819279243623706578674521267025571993553135401474644066212409380572779695894552355 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G026082E0LogY ^ 2) * q11EdgeS003G026082E0LogH2)) = q11EdgeS003G026082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G026082E0LogY ^ 2) 1 4 q11EdgeS003G026082E0LogH2 q11EdgeS003G026082E0LogH1 q11EdgeS003G026082E0LogH2_exact hBridge32
theorem q11EdgeS003G026082E0LogH0_exact : hsum (q11EdgeS003G026082E0LogY ^ 2) 0 6 = q11EdgeS003G026082E0LogH0 := by
  have hBridge1 : q11EdgeS003G026082E0LogY = N3.frac (-328943978469) (1870079277083) := rfl
  have hInt2 : (1870079277083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1870079277083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3497196502575275888988889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-328943978469 : Int) * (-328943978469 : Int) * (3497196502575275888988889 : Int) = (108204140971013935583961 : Int) * 1870079277083 * 1870079277083 := rfl
  have hBridge6 : (q11EdgeS003G026082E0LogY * q11EdgeS003G026082E0LogY) = N3.frac (108204140971013935583961) (3497196502575275888988889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082E0LogY ^ 2) = (q11EdgeS003G026082E0LogY * q11EdgeS003G026082E0LogY) := pow_two q11EdgeS003G026082E0LogY
  have hBridge8 : (q11EdgeS003G026082E0LogY ^ 2) = N3.frac (108204140971013935583961) (3497196502575275888988889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082E0LogH0 = N3.frac (203517230397265189532981481731776854291152624416449207406374677134891524910928475413304384439244754266147894495928826555412908) (201400667908033594562359614251448124042126144314470889660048360461898783992151141121144748602640103781630402103692861407927865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G026082E0LogH1 = N3.frac (58682481194465183101091921036462550470415655012339080044356066543918952811021807588100188684118946689) (172767530586049919633819279243623706578674521267025571993553135401474644066212409380572779695894552355) := rfl
  have hInt19 : (3497196502575275888988889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (172767530586049919633819279243623706578674521267025571993553135401474644066212409380572779695894552355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (201400667908033594562359614251448124042126144314470889660048360461898783992151141121144748602640103781630402103692861407927865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (108204140971013935583961 : Int) * (58682481194465183101091921036462550470415655012339080044356066543918952811021807588100188684118946689 : Int) * (201400667908033594562359614251448124042126144314470889660048360461898783992151141121144748602640103781630402103692861407927865 : Int) = (2116562489231594970621867480328730249026480101978317746326316672992740918777334292159635836604650484517492392235965147485043 : Int) * 3497196502575275888988889 * 172767530586049919633819279243623706578674521267025571993553135401474644066212409380572779695894552355 := rfl
  have hBridge23 : ((q11EdgeS003G026082E0LogY ^ 2) * q11EdgeS003G026082E0LogH1) = N3.frac (2116562489231594970621867480328730249026480101978317746326316672992740918777334292159635836604650484517492392235965147485043) (201400667908033594562359614251448124042126144314470889660048360461898783992151141121144748602640103781630402103692861407927865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (201400667908033594562359614251448124042126144314470889660048360461898783992151141121144748602640103781630402103692861407927865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (201400667908033594562359614251448124042126144314470889660048360461898783992151141121144748602640103781630402103692861407927865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 201400667908033594562359614251448124042126144314470889660048360461898783992151141121144748602640103781630402103692861407927865 + (2116562489231594970621867480328730249026480101978317746326316672992740918777334292159635836604650484517492392235965147485043 : Int) * 1) * (201400667908033594562359614251448124042126144314470889660048360461898783992151141121144748602640103781630402103692861407927865 : Int) = (203517230397265189532981481731776854291152624416449207406374677134891524910928475413304384439244754266147894495928826555412908 : Int) * 1 * 201400667908033594562359614251448124042126144314470889660048360461898783992151141121144748602640103781630402103692861407927865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G026082E0LogY ^ 2) * q11EdgeS003G026082E0LogH1)) = N3.frac (203517230397265189532981481731776854291152624416449207406374677134891524910928475413304384439244754266147894495928826555412908) (201400667908033594562359614251448124042126144314470889660048360461898783992151141121144748602640103781630402103692861407927865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (201400667908033594562359614251448124042126144314470889660048360461898783992151141121144748602640103781630402103692861407927865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (201400667908033594562359614251448124042126144314470889660048360461898783992151141121144748602640103781630402103692861407927865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (203517230397265189532981481731776854291152624416449207406374677134891524910928475413304384439244754266147894495928826555412908 : Int) * 201400667908033594562359614251448124042126144314470889660048360461898783992151141121144748602640103781630402103692861407927865 = (203517230397265189532981481731776854291152624416449207406374677134891524910928475413304384439244754266147894495928826555412908 : Int) * 201400667908033594562359614251448124042126144314470889660048360461898783992151141121144748602640103781630402103692861407927865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G026082E0LogY ^ 2) * q11EdgeS003G026082E0LogH1)) = q11EdgeS003G026082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G026082E0LogY ^ 2) 0 5 q11EdgeS003G026082E0LogH1 q11EdgeS003G026082E0LogH0 q11EdgeS003G026082E0LogH1_exact hBridge32
theorem q11EdgeS003G026082E0LogP0_exact : (q11EdgeS003G026082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G026082E0LogP0 := by
  have hBridge1 : q11EdgeS003G026082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G026082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G026082E0LogP1_exact : (q11EdgeS003G026082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G026082E0LogP1 := by
  have hBridge1 : q11EdgeS003G026082E0LogP1 = N3.frac (108204140971013935583961) (3497196502575275888988889) := rfl
  have hBridge2 : q11EdgeS003G026082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G026082E0LogY = N3.frac (-328943978469) (1870079277083) := rfl
  have hInt4 : (1870079277083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1870079277083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3497196502575275888988889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-328943978469 : Int) * (-328943978469 : Int) * (3497196502575275888988889 : Int) = (108204140971013935583961 : Int) * 1870079277083 * 1870079277083 := rfl
  have hBridge8 : (q11EdgeS003G026082E0LogY * q11EdgeS003G026082E0LogY) = N3.frac (108204140971013935583961) (3497196502575275888988889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082E0LogY ^ 2) = (q11EdgeS003G026082E0LogY * q11EdgeS003G026082E0LogY) := pow_two q11EdgeS003G026082E0LogY
  have hBridge10 : (q11EdgeS003G026082E0LogY ^ 2) = N3.frac (108204140971013935583961) (3497196502575275888988889) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3497196502575275888988889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3497196502575275888988889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (108204140971013935583961 : Int) * (3497196502575275888988889 : Int) = (108204140971013935583961 : Int) * 1 * 3497196502575275888988889 := rfl
  have hBridge15 : (q11EdgeS003G026082E0LogP0 * (q11EdgeS003G026082E0LogY ^ 2)) = N3.frac (108204140971013935583961) (3497196502575275888988889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3497196502575275888988889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3497196502575275888988889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (108204140971013935583961 : Int) * 3497196502575275888988889 = (108204140971013935583961 : Int) * 3497196502575275888988889 := rfl
  have hBridge19 : (q11EdgeS003G026082E0LogP0 * (q11EdgeS003G026082E0LogY ^ 2)) = q11EdgeS003G026082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082E0LogY ^ 2) 0 q11EdgeS003G026082E0LogP0 q11EdgeS003G026082E0LogP1 q11EdgeS003G026082E0LogP0_exact hBridge19
theorem q11EdgeS003G026082E0LogP2_exact : (q11EdgeS003G026082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G026082E0LogP2 := by
  have hBridge1 : q11EdgeS003G026082E0LogP2 = N3.frac (11708136123275056598623858695332762334080449521) (12230383377624741657644708203784512540194765454321) := rfl
  have hBridge2 : q11EdgeS003G026082E0LogP1 = N3.frac (108204140971013935583961) (3497196502575275888988889) := rfl
  have hBridge3 : q11EdgeS003G026082E0LogY = N3.frac (-328943978469) (1870079277083) := rfl
  have hInt4 : (1870079277083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1870079277083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3497196502575275888988889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-328943978469 : Int) * (-328943978469 : Int) * (3497196502575275888988889 : Int) = (108204140971013935583961 : Int) * 1870079277083 * 1870079277083 := rfl
  have hBridge8 : (q11EdgeS003G026082E0LogY * q11EdgeS003G026082E0LogY) = N3.frac (108204140971013935583961) (3497196502575275888988889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082E0LogY ^ 2) = (q11EdgeS003G026082E0LogY * q11EdgeS003G026082E0LogY) := pow_two q11EdgeS003G026082E0LogY
  have hBridge10 : (q11EdgeS003G026082E0LogY ^ 2) = N3.frac (108204140971013935583961) (3497196502575275888988889) := hBridge9.trans hBridge8
  have hInt11 : (3497196502575275888988889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3497196502575275888988889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12230383377624741657644708203784512540194765454321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (108204140971013935583961 : Int) * (108204140971013935583961 : Int) * (12230383377624741657644708203784512540194765454321 : Int) = (11708136123275056598623858695332762334080449521 : Int) * 3497196502575275888988889 * 3497196502575275888988889 := rfl
  have hBridge15 : (q11EdgeS003G026082E0LogP1 * (q11EdgeS003G026082E0LogY ^ 2)) = N3.frac (11708136123275056598623858695332762334080449521) (12230383377624741657644708203784512540194765454321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12230383377624741657644708203784512540194765454321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12230383377624741657644708203784512540194765454321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11708136123275056598623858695332762334080449521 : Int) * 12230383377624741657644708203784512540194765454321 = (11708136123275056598623858695332762334080449521 : Int) * 12230383377624741657644708203784512540194765454321 := rfl
  have hBridge19 : (q11EdgeS003G026082E0LogP1 * (q11EdgeS003G026082E0LogY ^ 2)) = q11EdgeS003G026082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082E0LogY ^ 2) 1 q11EdgeS003G026082E0LogP1 q11EdgeS003G026082E0LogP2 q11EdgeS003G026082E0LogP1_exact hBridge19
theorem q11EdgeS003G026082E0LogP3_exact : (q11EdgeS003G026082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G026082E0LogP3 := by
  have hBridge1 : q11EdgeS003G026082E0LogP3 = N3.frac (1266868811590674818119472487471297505211586567253674061327028517732681) (42772053973384036264006759264874005070863906408701784196188898127406039369) := rfl
  have hBridge2 : q11EdgeS003G026082E0LogP2 = N3.frac (11708136123275056598623858695332762334080449521) (12230383377624741657644708203784512540194765454321) := rfl
  have hBridge3 : q11EdgeS003G026082E0LogY = N3.frac (-328943978469) (1870079277083) := rfl
  have hInt4 : (1870079277083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1870079277083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3497196502575275888988889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-328943978469 : Int) * (-328943978469 : Int) * (3497196502575275888988889 : Int) = (108204140971013935583961 : Int) * 1870079277083 * 1870079277083 := rfl
  have hBridge8 : (q11EdgeS003G026082E0LogY * q11EdgeS003G026082E0LogY) = N3.frac (108204140971013935583961) (3497196502575275888988889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082E0LogY ^ 2) = (q11EdgeS003G026082E0LogY * q11EdgeS003G026082E0LogY) := pow_two q11EdgeS003G026082E0LogY
  have hBridge10 : (q11EdgeS003G026082E0LogY ^ 2) = N3.frac (108204140971013935583961) (3497196502575275888988889) := hBridge9.trans hBridge8
  have hInt11 : (12230383377624741657644708203784512540194765454321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3497196502575275888988889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (42772053973384036264006759264874005070863906408701784196188898127406039369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11708136123275056598623858695332762334080449521 : Int) * (108204140971013935583961 : Int) * (42772053973384036264006759264874005070863906408701784196188898127406039369 : Int) = (1266868811590674818119472487471297505211586567253674061327028517732681 : Int) * 12230383377624741657644708203784512540194765454321 * 3497196502575275888988889 := rfl
  have hBridge15 : (q11EdgeS003G026082E0LogP2 * (q11EdgeS003G026082E0LogY ^ 2)) = N3.frac (1266868811590674818119472487471297505211586567253674061327028517732681) (42772053973384036264006759264874005070863906408701784196188898127406039369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (42772053973384036264006759264874005070863906408701784196188898127406039369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (42772053973384036264006759264874005070863906408701784196188898127406039369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1266868811590674818119472487471297505211586567253674061327028517732681 : Int) * 42772053973384036264006759264874005070863906408701784196188898127406039369 = (1266868811590674818119472487471297505211586567253674061327028517732681 : Int) * 42772053973384036264006759264874005070863906408701784196188898127406039369 := rfl
  have hBridge19 : (q11EdgeS003G026082E0LogP2 * (q11EdgeS003G026082E0LogY ^ 2)) = q11EdgeS003G026082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082E0LogY ^ 2) 2 q11EdgeS003G026082E0LogP2 q11EdgeS003G026082E0LogP3 q11EdgeS003G026082E0LogP2_exact hBridge19
theorem q11EdgeS003G026082E0LogP4_exact : (q11EdgeS003G026082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G026082E0LogP4 := by
  have hBridge1 : q11EdgeS003G026082E0LogP4 = N3.frac (137080451481138271325510680293392858883173305892648006349193876413351538886760756153429129441) (149582277563679584098544830513959919115735516248506988739007043637640384472911176952876865537571041) := rfl
  have hBridge2 : q11EdgeS003G026082E0LogP3 = N3.frac (1266868811590674818119472487471297505211586567253674061327028517732681) (42772053973384036264006759264874005070863906408701784196188898127406039369) := rfl
  have hBridge3 : q11EdgeS003G026082E0LogY = N3.frac (-328943978469) (1870079277083) := rfl
  have hInt4 : (1870079277083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1870079277083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3497196502575275888988889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-328943978469 : Int) * (-328943978469 : Int) * (3497196502575275888988889 : Int) = (108204140971013935583961 : Int) * 1870079277083 * 1870079277083 := rfl
  have hBridge8 : (q11EdgeS003G026082E0LogY * q11EdgeS003G026082E0LogY) = N3.frac (108204140971013935583961) (3497196502575275888988889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082E0LogY ^ 2) = (q11EdgeS003G026082E0LogY * q11EdgeS003G026082E0LogY) := pow_two q11EdgeS003G026082E0LogY
  have hBridge10 : (q11EdgeS003G026082E0LogY ^ 2) = N3.frac (108204140971013935583961) (3497196502575275888988889) := hBridge9.trans hBridge8
  have hInt11 : (42772053973384036264006759264874005070863906408701784196188898127406039369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3497196502575275888988889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (149582277563679584098544830513959919115735516248506988739007043637640384472911176952876865537571041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1266868811590674818119472487471297505211586567253674061327028517732681 : Int) * (108204140971013935583961 : Int) * (149582277563679584098544830513959919115735516248506988739007043637640384472911176952876865537571041 : Int) = (137080451481138271325510680293392858883173305892648006349193876413351538886760756153429129441 : Int) * 42772053973384036264006759264874005070863906408701784196188898127406039369 * 3497196502575275888988889 := rfl
  have hBridge15 : (q11EdgeS003G026082E0LogP3 * (q11EdgeS003G026082E0LogY ^ 2)) = N3.frac (137080451481138271325510680293392858883173305892648006349193876413351538886760756153429129441) (149582277563679584098544830513959919115735516248506988739007043637640384472911176952876865537571041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (149582277563679584098544830513959919115735516248506988739007043637640384472911176952876865537571041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (149582277563679584098544830513959919115735516248506988739007043637640384472911176952876865537571041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137080451481138271325510680293392858883173305892648006349193876413351538886760756153429129441 : Int) * 149582277563679584098544830513959919115735516248506988739007043637640384472911176952876865537571041 = (137080451481138271325510680293392858883173305892648006349193876413351538886760756153429129441 : Int) * 149582277563679584098544830513959919115735516248506988739007043637640384472911176952876865537571041 := rfl
  have hBridge19 : (q11EdgeS003G026082E0LogP3 * (q11EdgeS003G026082E0LogY ^ 2)) = q11EdgeS003G026082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082E0LogY ^ 2) 3 q11EdgeS003G026082E0LogP3 q11EdgeS003G026082E0LogP4 q11EdgeS003G026082E0LogP3_exact hBridge19
theorem q11EdgeS003G026082E0LogP5_exact : (q11EdgeS003G026082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G026082E0LogP5 := by
  have hBridge1 : q11EdgeS003G026082E0LogP5 = N3.frac (14832672496435321554189831868220299595326024814930714157784658187985340232632274582287766238080466386242388192495801) (523118617942944401460674322731034088421106868349275038078047689511425412966626340574401944422441828004234810658942497163449) := rfl
  have hBridge2 : q11EdgeS003G026082E0LogP4 = N3.frac (137080451481138271325510680293392858883173305892648006349193876413351538886760756153429129441) (149582277563679584098544830513959919115735516248506988739007043637640384472911176952876865537571041) := rfl
  have hBridge3 : q11EdgeS003G026082E0LogY = N3.frac (-328943978469) (1870079277083) := rfl
  have hInt4 : (1870079277083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1870079277083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3497196502575275888988889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-328943978469 : Int) * (-328943978469 : Int) * (3497196502575275888988889 : Int) = (108204140971013935583961 : Int) * 1870079277083 * 1870079277083 := rfl
  have hBridge8 : (q11EdgeS003G026082E0LogY * q11EdgeS003G026082E0LogY) = N3.frac (108204140971013935583961) (3497196502575275888988889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082E0LogY ^ 2) = (q11EdgeS003G026082E0LogY * q11EdgeS003G026082E0LogY) := pow_two q11EdgeS003G026082E0LogY
  have hBridge10 : (q11EdgeS003G026082E0LogY ^ 2) = N3.frac (108204140971013935583961) (3497196502575275888988889) := hBridge9.trans hBridge8
  have hInt11 : (149582277563679584098544830513959919115735516248506988739007043637640384472911176952876865537571041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3497196502575275888988889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (523118617942944401460674322731034088421106868349275038078047689511425412966626340574401944422441828004234810658942497163449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137080451481138271325510680293392858883173305892648006349193876413351538886760756153429129441 : Int) * (108204140971013935583961 : Int) * (523118617942944401460674322731034088421106868349275038078047689511425412966626340574401944422441828004234810658942497163449 : Int) = (14832672496435321554189831868220299595326024814930714157784658187985340232632274582287766238080466386242388192495801 : Int) * 149582277563679584098544830513959919115735516248506988739007043637640384472911176952876865537571041 * 3497196502575275888988889 := rfl
  have hBridge15 : (q11EdgeS003G026082E0LogP4 * (q11EdgeS003G026082E0LogY ^ 2)) = N3.frac (14832672496435321554189831868220299595326024814930714157784658187985340232632274582287766238080466386242388192495801) (523118617942944401460674322731034088421106868349275038078047689511425412966626340574401944422441828004234810658942497163449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (523118617942944401460674322731034088421106868349275038078047689511425412966626340574401944422441828004234810658942497163449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (523118617942944401460674322731034088421106868349275038078047689511425412966626340574401944422441828004234810658942497163449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14832672496435321554189831868220299595326024814930714157784658187985340232632274582287766238080466386242388192495801 : Int) * 523118617942944401460674322731034088421106868349275038078047689511425412966626340574401944422441828004234810658942497163449 = (14832672496435321554189831868220299595326024814930714157784658187985340232632274582287766238080466386242388192495801 : Int) * 523118617942944401460674322731034088421106868349275038078047689511425412966626340574401944422441828004234810658942497163449 := rfl
  have hBridge19 : (q11EdgeS003G026082E0LogP4 * (q11EdgeS003G026082E0LogY ^ 2)) = q11EdgeS003G026082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082E0LogY ^ 2) 4 q11EdgeS003G026082E0LogP4 q11EdgeS003G026082E0LogP5 q11EdgeS003G026082E0LogP4_exact hBridge19
theorem q11EdgeS003G026082E0LogP6_exact : (q11EdgeS003G026082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G026082E0LogP6 := by
  have hBridge1 : q11EdgeS003G026082E0LogP6 = N3.frac (1604956585781168730386211473060422037709843499252462420468613528087358672519076929136494596048433010668272218411321054785516451264975447761) (1829448601102077124352520252880089765172992633665151517699653424370167984280787123221265798417445635145722255174529541414773532929749591695177918161) := rfl
  have hBridge2 : q11EdgeS003G026082E0LogP5 = N3.frac (14832672496435321554189831868220299595326024814930714157784658187985340232632274582287766238080466386242388192495801) (523118617942944401460674322731034088421106868349275038078047689511425412966626340574401944422441828004234810658942497163449) := rfl
  have hBridge3 : q11EdgeS003G026082E0LogY = N3.frac (-328943978469) (1870079277083) := rfl
  have hInt4 : (1870079277083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1870079277083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3497196502575275888988889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-328943978469 : Int) * (-328943978469 : Int) * (3497196502575275888988889 : Int) = (108204140971013935583961 : Int) * 1870079277083 * 1870079277083 := rfl
  have hBridge8 : (q11EdgeS003G026082E0LogY * q11EdgeS003G026082E0LogY) = N3.frac (108204140971013935583961) (3497196502575275888988889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082E0LogY ^ 2) = (q11EdgeS003G026082E0LogY * q11EdgeS003G026082E0LogY) := pow_two q11EdgeS003G026082E0LogY
  have hBridge10 : (q11EdgeS003G026082E0LogY ^ 2) = N3.frac (108204140971013935583961) (3497196502575275888988889) := hBridge9.trans hBridge8
  have hInt11 : (523118617942944401460674322731034088421106868349275038078047689511425412966626340574401944422441828004234810658942497163449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3497196502575275888988889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1829448601102077124352520252880089765172992633665151517699653424370167984280787123221265798417445635145722255174529541414773532929749591695177918161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14832672496435321554189831868220299595326024814930714157784658187985340232632274582287766238080466386242388192495801 : Int) * (108204140971013935583961 : Int) * (1829448601102077124352520252880089765172992633665151517699653424370167984280787123221265798417445635145722255174529541414773532929749591695177918161 : Int) = (1604956585781168730386211473060422037709843499252462420468613528087358672519076929136494596048433010668272218411321054785516451264975447761 : Int) * 523118617942944401460674322731034088421106868349275038078047689511425412966626340574401944422441828004234810658942497163449 * 3497196502575275888988889 := rfl
  have hBridge15 : (q11EdgeS003G026082E0LogP5 * (q11EdgeS003G026082E0LogY ^ 2)) = N3.frac (1604956585781168730386211473060422037709843499252462420468613528087358672519076929136494596048433010668272218411321054785516451264975447761) (1829448601102077124352520252880089765172992633665151517699653424370167984280787123221265798417445635145722255174529541414773532929749591695177918161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1829448601102077124352520252880089765172992633665151517699653424370167984280787123221265798417445635145722255174529541414773532929749591695177918161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1829448601102077124352520252880089765172992633665151517699653424370167984280787123221265798417445635145722255174529541414773532929749591695177918161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1604956585781168730386211473060422037709843499252462420468613528087358672519076929136494596048433010668272218411321054785516451264975447761 : Int) * 1829448601102077124352520252880089765172992633665151517699653424370167984280787123221265798417445635145722255174529541414773532929749591695177918161 = (1604956585781168730386211473060422037709843499252462420468613528087358672519076929136494596048433010668272218411321054785516451264975447761 : Int) * 1829448601102077124352520252880089765172992633665151517699653424370167984280787123221265798417445635145722255174529541414773532929749591695177918161 := rfl
  have hBridge19 : (q11EdgeS003G026082E0LogP5 * (q11EdgeS003G026082E0LogY ^ 2)) = q11EdgeS003G026082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082E0LogY ^ 2) 5 q11EdgeS003G026082E0LogP5 q11EdgeS003G026082E0LogP6 q11EdgeS003G026082E0LogP5_exact hBridge19
def q11EdgeS003G026082E0LogPositive : QI := ⟨((1895500438551 : Rat) / 1099511627776), ((947750219627 : Rat) / 549755813888)⟩
theorem q11EdgeS003G026082E0LogPositive_exact : logPos q11EdgeS003G026082E0LogArgument q11EdgeS003G026082E0LogK = q11EdgeS003G026082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G026082E0LogArgument q11EdgeS003G026082E0LogK q11EdgeS003G026082E0LogDown q11EdgeS003G026082E0LogUp q11EdgeS003G026082E0LogY q11EdgeS003G026082E0LogH0 q11EdgeS003G026082E0LogP6 q11EdgeS003G026082E0LogPositive
    q11EdgeS003G026082E0LogDown_exact q11EdgeS003G026082E0LogUp_exact q11EdgeS003G026082E0LogY_exact q11EdgeS003G026082E0LogH0_exact q11EdgeS003G026082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G026082E0LogDown = N3.frac (770567649307) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G026082E0LogUp = N3.frac (192641912327) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G026082E0LogY = N3.frac (-328943978469) (1870079277083) := rfl
  have hBridge7 : q11EdgeS003G026082E0LogH0 = N3.frac (203517230397265189532981481731776854291152624416449207406374677134891524910928475413304384439244754266147894495928826555412908) (201400667908033594562359614251448124042126144314470889660048360461898783992151141121144748602640103781630402103692861407927865) := rfl
  have hBridge8 : q11EdgeS003G026082E0LogP6 = N3.frac (1604956585781168730386211473060422037709843499252462420468613528087358672519076929136494596048433010668272218411321054785516451264975447761) (1829448601102077124352520252880089765172992633665151517699653424370167984280787123221265798417445635145722255174529541414773532929749591695177918161) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (770567649307 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 770567649306 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G026082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1870079277083 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1870079277082 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-328943978469 : Int) * 1 < (0 : Int) * 1870079277083 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 328943978468 rfl
  have hBridge16 : q11EdgeS003G026082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G026082E0LogY) = N3.frac (328943978469) (1870079277083) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-328943978469) (1870079277083))
  have hInt18 : (1870079277083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (201400667908033594562359614251448124042126144314470889660048360461898783992151141121144748602640103781630402103692861407927865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (376635215445488822447255387182022851994575771797899851951111097559407077933558778733903885592226979705175476861168548666405451344211617795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-328943978469 : Int) * (203517230397265189532981481731776854291152624416449207406374677134891524910928475413304384439244754266147894495928826555412908 : Int) * (376635215445488822447255387182022851994575771797899851951111097559407077933558778733903885592226979705175476861168548666405451344211617795 : Int) = (-66945767453868512822220264692153322391061459143237311770514627128806584378951033559152993311126225085944948902638495530600179044556677852 : Int) * 1870079277083 * 201400667908033594562359614251448124042126144314470889660048360461898783992151141121144748602640103781630402103692861407927865 := rfl
  have hBridge22 : (q11EdgeS003G026082E0LogY * q11EdgeS003G026082E0LogH0) = N3.frac (-66945767453868512822220264692153322391061459143237311770514627128806584378951033559152993311126225085944948902638495530600179044556677852) (376635215445488822447255387182022851994575771797899851951111097559407077933558778733903885592226979705175476861168548666405451344211617795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (376635215445488822447255387182022851994575771797899851951111097559407077933558778733903885592226979705175476861168548666405451344211617795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (376635215445488822447255387182022851994575771797899851951111097559407077933558778733903885592226979705175476861168548666405451344211617795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-66945767453868512822220264692153322391061459143237311770514627128806584378951033559152993311126225085944948902638495530600179044556677852 : Int) * (376635215445488822447255387182022851994575771797899851951111097559407077933558778733903885592226979705175476861168548666405451344211617795 : Int) = (-133891534907737025644440529384306644782122918286474623541029254257613168757902067118305986622252450171889897805276991061200358089113355704 : Int) * 1 * 376635215445488822447255387182022851994575771797899851951111097559407077933558778733903885592226979705175476861168548666405451344211617795 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G026082E0LogY * q11EdgeS003G026082E0LogH0)) = N3.frac (-133891534907737025644440529384306644782122918286474623541029254257613168757902067118305986622252450171889897805276991061200358089113355704) (376635215445488822447255387182022851994575771797899851951111097559407077933558778733903885592226979705175476861168548666405451344211617795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1870079277083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1829448601102077124352520252880089765172992633665151517699653424370167984280787123221265798417445635145722255174529541414773532929749591695177918161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3421213917409478025798872568955114616738857294800210798909428154965809158635085691079839986556689538828766052316688660803567197517428011461532741691587816804363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (328943978469 : Int) * (1604956585781168730386211473060422037709843499252462420468613528087358672519076929136494596048433010668272218411321054785516451264975447761 : Int) * (3421213917409478025798872568955114616738857294800210798909428154965809158635085691079839986556689538828766052316688660803567197517428011461532741691587816804363 : Int) = (527940804596880518393818012848868240308479866087461616033859233273450237924195663369629717164690600742452983914524458431213292957951371502108018257909 : Int) * 1870079277083 * 1829448601102077124352520252880089765172992633665151517699653424370167984280787123221265798417445635145722255174529541414773532929749591695177918161 := rfl
  have hBridge32 : ((-q11EdgeS003G026082E0LogY) * q11EdgeS003G026082E0LogP6) = N3.frac (527940804596880518393818012848868240308479866087461616033859233273450237924195663369629717164690600742452983914524458431213292957951371502108018257909) (3421213917409478025798872568955114616738857294800210798909428154965809158635085691079839986556689538828766052316688660803567197517428011461532741691587816804363) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1870079277083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1870079277083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3497196502575275888988889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-328943978469 : Int) * (-328943978469 : Int) * (3497196502575275888988889 : Int) = (108204140971013935583961 : Int) * 1870079277083 * 1870079277083 := rfl
  have hBridge37 : (q11EdgeS003G026082E0LogY * q11EdgeS003G026082E0LogY) = N3.frac (108204140971013935583961) (3497196502575275888988889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G026082E0LogY ^ 2) = (q11EdgeS003G026082E0LogY * q11EdgeS003G026082E0LogY) := pow_two q11EdgeS003G026082E0LogY
  have hBridge39 : (q11EdgeS003G026082E0LogY ^ 2) = N3.frac (108204140971013935583961) (3497196502575275888988889) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3497196502575275888988889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3497196502575275888988889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3497196502575275888988889 - (108204140971013935583961 : Int) * 1) * (3497196502575275888988889 : Int) = (3388992361604261953404928 : Int) * 1 * 3497196502575275888988889 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G026082E0LogY ^ 2)) = N3.frac (3388992361604261953404928) (3497196502575275888988889) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3421213917409478025798872568955114616738857294800210798909428154965809158635085691079839986556689538828766052316688660803567197517428011461532741691587816804363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3497196502575275888988889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3315360696768667953742365761006577765146372541601237103352954075460066426982448663949040366524153022276237901839123255215060063657317703553757605223390066507776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3388992361604261953404928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (527940804596880518393818012848868240308479866087461616033859233273450237924195663369629717164690600742452983914524458431213292957951371502108018257909 : Int) * 3497196502575275888988889 * (3315360696768667953742365761006577765146372541601237103352954075460066426982448663949040366524153022276237901839123255215060063657317703553757605223390066507776 : Int) = (527940804596880518393818012848868240308479866087461616033859233273450237924195663369629717164690600742452983914524458431213292957951371502108018257909 : Int) * 3421213917409478025798872568955114616738857294800210798909428154965809158635085691079839986556689538828766052316688660803567197517428011461532741691587816804363 * (3388992361604261953404928 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G026082E0LogY) * q11EdgeS003G026082E0LogP6) / ((1 : Rat) - (q11EdgeS003G026082E0LogY ^ 2))) = N3.frac (527940804596880518393818012848868240308479866087461616033859233273450237924195663369629717164690600742452983914524458431213292957951371502108018257909) (3315360696768667953742365761006577765146372541601237103352954075460066426982448663949040366524153022276237901839123255215060063657317703553757605223390066507776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3315360696768667953742365761006577765146372541601237103352954075460066426982448663949040366524153022276237901839123255215060063657317703553757605223390066507776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1657680348384333976871182880503288882573186270800618551676477037730033213491224331974520183262076511138118950919561627607530031828658851776878802611695033253888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (527940804596880518393818012848868240308479866087461616033859233273450237924195663369629717164690600742452983914524458431213292957951371502108018257909 : Int) * (1657680348384333976871182880503288882573186270800618551676477037730033213491224331974520183262076511138118950919561627607530031828658851776878802611695033253888 : Int) = (527940804596880518393818012848868240308479866087461616033859233273450237924195663369629717164690600742452983914524458431213292957951371502108018257909 : Int) * 1 * 3315360696768667953742365761006577765146372541601237103352954075460066426982448663949040366524153022276237901839123255215060063657317703553757605223390066507776 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G026082E0LogY) * q11EdgeS003G026082E0LogP6) / ((1 : Rat) - (q11EdgeS003G026082E0LogY ^ 2)))) = N3.frac (527940804596880518393818012848868240308479866087461616033859233273450237924195663369629717164690600742452983914524458431213292957951371502108018257909) (1657680348384333976871182880503288882573186270800618551676477037730033213491224331974520183262076511138118950919561627607530031828658851776878802611695033253888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS003G026082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS003G026082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G026082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G026082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((192641912327 : Int) * 1099511627776 - (770567649307 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G026082E0LogUp - q11EdgeS003G026082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (770567649307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (770567649307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (770567649307 : Int) = (1 : Int) * 1099511627776 * (770567649307 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G026082E0LogUp - q11EdgeS003G026082E0LogDown) / q11EdgeS003G026082E0LogDown) = N3.frac (1) (770567649307) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (376635215445488822447255387182022851994575771797899851951111097559407077933558778733903885592226979705175476861168548666405451344211617795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1657680348384333976871182880503288882573186270800618551676477037730033213491224331974520183262076511138118950919561627607530031828658851776878802611695033253888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (638206934127968581095405408993766219790676714258238142395443659526062787194121367810190270555899456788175796104031226628899062254033657934098339005502587802746880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-133891534907737025644440529384306644782122918286474623541029254257613168757902067118305986622252450171889897805276991061200358089113355704 : Int) * 1657680348384333976871182880503288882573186270800618551676477037730033213491224331974520183262076511138118950919561627607530031828658851776878802611695033253888 - (527940804596880518393818012848868240308479866087461616033859233273450237924195663369629717164690600742452983914524458431213292957951371502108018257909 : Int) * 376635215445488822447255387182022851994575771797899851951111097559407077933558778733903885592226979705175476861168548666405451344211617795) * (638206934127968581095405408993766219790676714258238142395443659526062787194121367810190270555899456788175796104031226628899062254033657934098339005502587802746880 : Int) = (-226878694746152799836600668369445989270025329941435290418212197832198536901575719695937102588220527112457654258860000650823625454801813830605528078507198434549621 : Int) * 376635215445488822447255387182022851994575771797899851951111097559407077933558778733903885592226979705175476861168548666405451344211617795 * 1657680348384333976871182880503288882573186270800618551676477037730033213491224331974520183262076511138118950919561627607530031828658851776878802611695033253888 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G026082E0LogY * q11EdgeS003G026082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G026082E0LogY) * q11EdgeS003G026082E0LogP6) / ((1 : Rat) - (q11EdgeS003G026082E0LogY ^ 2))))) = N3.frac (-226878694746152799836600668369445989270025329941435290418212197832198536901575719695937102588220527112457654258860000650823625454801813830605528078507198434549621) (638206934127968581095405408993766219790676714258238142395443659526062787194121367810190270555899456788175796104031226628899062254033657934098339005502587802746880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G026082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (638206934127968581095405408993766219790676714258238142395443659526062787194121367810190270555899456788175796104031226628899062254033657934098339005502587802746880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (60864156163021906003513852023483869532649680543731512298149457886320379943287026196497942977514215163056926355746386206521898484614721101198038006353625088000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-226878694746152799836600668369445989270025329941435290418212197832198536901575719695937102588220527112457654258860000650823625454801813830605528078507198434549621 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 638206934127968581095405408993766219790676714258238142395443659526062787194121367810190270555899456788175796104031226628899062254033657934098339005502587802746880) * (60864156163021906003513852023483869532649680543731512298149457886320379943287026196497942977514215163056926355746386206521898484614721101198038006353625088000000000000000000000 : Int) = (104926616312758606063377852905106049043625594720117005853914891373689379878139150350927021497282072039843394733469452379975266839077817228259773887563730765152481761532319607963 : Int) * 638206934127968581095405408993766219790676714258238142395443659526062787194121367810190270555899456788175796104031226628899062254033657934098339005502587802746880 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G026082E0LogY * q11EdgeS003G026082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G026082E0LogY) * q11EdgeS003G026082E0LogP6) / ((1 : Rat) - (q11EdgeS003G026082E0LogY ^ 2))))) + ((q11EdgeS003G026082E0LogK : Rat) * L2.lo)) = N3.frac (104926616312758606063377852905106049043625594720117005853914891373689379878139150350927021497282072039843394733469452379975266839077817228259773887563730765152481761532319607963) (60864156163021906003513852023483869532649680543731512298149457886320379943287026196497942977514215163056926355746386206521898484614721101198038006353625088000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (376635215445488822447255387182022851994575771797899851951111097559407077933558778733903885592226979705175476861168548666405451344211617795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1657680348384333976871182880503288882573186270800618551676477037730033213491224331974520183262076511138118950919561627607530031828658851776878802611695033253888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (638206934127968581095405408993766219790676714258238142395443659526062787194121367810190270555899456788175796104031226628899062254033657934098339005502587802746880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-133891534907737025644440529384306644782122918286474623541029254257613168757902067118305986622252450171889897805276991061200358089113355704 : Int) * 1657680348384333976871182880503288882573186270800618551676477037730033213491224331974520183262076511138118950919561627607530031828658851776878802611695033253888 + (527940804596880518393818012848868240308479866087461616033859233273450237924195663369629717164690600742452983914524458431213292957951371502108018257909 : Int) * 376635215445488822447255387182022851994575771797899851951111097559407077933558778733903885592226979705175476861168548666405451344211617795) * (638206934127968581095405408993766219790676714258238142395443659526062787194121367810190270555899456788175796104031226628899062254033657934098339005502587802746880 : Int) = (-226878694339638380297002669206206119376396784903905793530866753486126927281019036494306441793605644895645891687171203036639792462767578252982972021884024375959691 : Int) * 376635215445488822447255387182022851994575771797899851951111097559407077933558778733903885592226979705175476861168548666405451344211617795 * 1657680348384333976871182880503288882573186270800618551676477037730033213491224331974520183262076511138118950919561627607530031828658851776878802611695033253888 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G026082E0LogY * q11EdgeS003G026082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G026082E0LogY) * q11EdgeS003G026082E0LogP6) / ((1 : Rat) - (q11EdgeS003G026082E0LogY ^ 2))))) = N3.frac (-226878694339638380297002669206206119376396784903905793530866753486126927281019036494306441793605644895645891687171203036639792462767578252982972021884024375959691) (638206934127968581095405408993766219790676714258238142395443659526062787194121367810190270555899456788175796104031226628899062254033657934098339005502587802746880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (638206934127968581095405408993766219790676714258238142395443659526062787194121367810190270555899456788175796104031226628899062254033657934098339005502587802746880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (770567649307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (638206934127968581095405408993766219790676714258238142395443659526062787194121367810190270555899456788175796104031226628899062254033657934098339005502587802746880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-226878694339638380297002669206206119376396784903905793530866753486126927281019036494306441793605644895645891687171203036639792462767578252982972021884024375959691 : Int) * 770567649307 + (1 : Int) * 638206934127968581095405408993766219790676714258238142395443659526062787194121367810190270555899456788175796104031226628899062254033657934098339005502587802746880) * (638206934127968581095405408993766219790676714258238142395443659526062787194121367810190270555899456788175796104031226628899062254033657934098339005502587802746880 : Int) = (-226878694338810150699378201461876128939068602760703821660522592725492936136120313260066155987241066348432610166714199826369111554548188389354423855569642740211851 : Int) * 638206934127968581095405408993766219790676714258238142395443659526062787194121367810190270555899456788175796104031226628899062254033657934098339005502587802746880 * 770567649307 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G026082E0LogY * q11EdgeS003G026082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G026082E0LogY) * q11EdgeS003G026082E0LogP6) / ((1 : Rat) - (q11EdgeS003G026082E0LogY ^ 2))))) + ((q11EdgeS003G026082E0LogUp - q11EdgeS003G026082E0LogDown) / q11EdgeS003G026082E0LogDown)) = N3.frac (-226878694338810150699378201461876128939068602760703821660522592725492936136120313260066155987241066348432610166714199826369111554548188389354423855569642740211851) (638206934127968581095405408993766219790676714258238142395443659526062787194121367810190270555899456788175796104031226628899062254033657934098339005502587802746880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G026082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (638206934127968581095405408993766219790676714258238142395443659526062787194121367810190270555899456788175796104031226628899062254033657934098339005502587802746880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (60864156163021906003513852023483869532649680543731512298149457886320379943287026196497942977514215163056926355746386206521898484614721101198038006353625088000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-226878694338810150699378201461876128939068602760703821660522592725492936136120313260066155987241066348432610166714199826369111554548188389354423855569642740211851 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 638206934127968581095405408993766219790676714258238142395443659526062787194121367810190270555899456788175796104031226628899062254033657934098339005502587802746880) * (60864156163021906003513852023483869532649680543731512298149457886320379943287026196497942977514215163056926355746386206521898484614721101198038006353625088000000000000000000000 : Int) = (104926616351605828309465603121585709657090230894100843688946556722646471704829989871805730809965351541515721289085211199061250238332207860997677616973869531263861863405384389477 : Int) * 638206934127968581095405408993766219790676714258238142395443659526062787194121367810190270555899456788175796104031226628899062254033657934098339005502587802746880 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G026082E0LogY * q11EdgeS003G026082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G026082E0LogY) * q11EdgeS003G026082E0LogP6) / ((1 : Rat) - (q11EdgeS003G026082E0LogY ^ 2))))) + ((q11EdgeS003G026082E0LogUp - q11EdgeS003G026082E0LogDown) / q11EdgeS003G026082E0LogDown)) + ((q11EdgeS003G026082E0LogK : Rat) * L2.hi)) = N3.frac (104926616351605828309465603121585709657090230894100843688946556722646471704829989871805730809965351541515721289085211199061250238332207860997677616973869531263861863405384389477) (60864156163021906003513852023483869532649680543731512298149457886320379943287026196497942977514215163056926355746386206521898484614721101198038006353625088000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (60864156163021906003513852023483869532649680543731512298149457886320379943287026196497942977514215163056926355746386206521898484614721101198038006353625088000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1895500438551 : Int) * 60864156163021906003513852023483869532649680543731512298149457886320379943287026196497942977514215163056926355746386206521898484614721101198038006353625088000000000000000000000 ≤ (104926616312758606063377852905106049043625594720117005853914891373689379878139150350927021497282072039843394733469452379975266839077817228259773887563730765152481761532319607963 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24437790616920211124048995848928803718786544476535787188245082227295056250894622812370214939329790423317960882247074882098893785485842352835137839579230980552592184480301580288 rfl
  have hInt115 : (104926616312758606063377852905106049043625594720117005853914891373689379878139150350927021497282072039843394733469452379975266839077817228259773887563730765152481761532319607963 : Int) * 1099511627776 < ((1895500438551 : Int)+1) * 60864156163021906003513852023483869532649680543731512298149457886320379943287026196497942977514215163056926355746386206521898484614721101198038006353625088000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36426365546101694879464856174555065813863136067195725109904375659025323692392403384127728038184424739738965473499311324423004699128878748362900166774394107447407815519698419711 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G026082E0LogY * q11EdgeS003G026082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G026082E0LogY) * q11EdgeS003G026082E0LogP6) / ((1 : Rat) - (q11EdgeS003G026082E0LogY ^ 2))))) + ((q11EdgeS003G026082E0LogK : Rat) * L2.lo))) = N3.frac (1895500438551) 1099511627776 := root129_rdn_cert (1895500438551 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (60864156163021906003513852023483869532649680543731512298149457886320379943287026196497942977514215163056926355746386206521898484614721101198038006353625088000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1895500439254 : Int)-1) * 60864156163021906003513852023483869532649680543731512298149457886320379943287026196497942977514215163056926355746386206521898484614721101198038006353625088000000000000000000000 < (104926616351605828309465603121585709657090230894100843688946556722646471704829989871805730809965351541515721289085211199061250238332207860997677616973869531263861863405384389477 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10772730547523284912572896869789254467293083488296278223232744374338581172743847121137051946064631295470032318941061723634906902570754409535176424498100732862756636836235313151 rfl
  have hInt119 : (104926616351605828309465603121585709657090230894100843688946556722646471704829989871805730809965351541515721289085211199061250238332207860997677616973869531263861863405384389477 : Int) * 1099511627776 ≤ (1895500439254 : Int) * 60864156163021906003513852023483869532649680543731512298149457886320379943287026196497942977514215163056926355746386206521898484614721101198038006353625088000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50091425615498621090940955153694615065356597055435234074916713511981798770543179075360891031449583867586894036805324482886991582043966691662861581855524355137243363163764686848 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G026082E0LogY * q11EdgeS003G026082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G026082E0LogY) * q11EdgeS003G026082E0LogP6) / ((1 : Rat) - (q11EdgeS003G026082E0LogY ^ 2))))) + ((q11EdgeS003G026082E0LogUp - q11EdgeS003G026082E0LogDown) / q11EdgeS003G026082E0LogDown)) + ((q11EdgeS003G026082E0LogK : Rat) * L2.hi))) = N3.frac (1895500439254) 1099511627776 := root129_rup_cert (1895500439254 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G026082E0LogPositive.lo = N3.frac (1895500438551) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G026082E0LogPositive.hi = N3.frac (947750219627) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1895500438551 : Int) * 1099511627776 = (1895500438551 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G026082E0LogY * q11EdgeS003G026082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G026082E0LogY) * q11EdgeS003G026082E0LogP6) / ((1 : Rat) - (q11EdgeS003G026082E0LogY ^ 2))))) + ((q11EdgeS003G026082E0LogK : Rat) * L2.lo))) = q11EdgeS003G026082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1895500439254 : Int) * 549755813888 = (947750219627 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G026082E0LogY * q11EdgeS003G026082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G026082E0LogY) * q11EdgeS003G026082E0LogP6) / ((1 : Rat) - (q11EdgeS003G026082E0LogY ^ 2))))) + ((q11EdgeS003G026082E0LogUp - q11EdgeS003G026082E0LogDown) / q11EdgeS003G026082E0LogDown)) + ((q11EdgeS003G026082E0LogK : Rat) * L2.hi))) = q11EdgeS003G026082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G026082E0LogValue : QI := ⟨((1895500438551 : Rat) / 1099511627776), ((947750219627 : Rat) / 549755813888)⟩
theorem q11EdgeS003G026082E0LogValue_exact : logI q11EdgeS003G026082E0LogArgument = q11EdgeS003G026082E0LogValue := by
  refine q11LogI082_exact q11EdgeS003G026082E0LogArgument q11EdgeS003G026082E0LogK q11EdgeS003G026082E0LogPositive q11EdgeS003G026082E0LogValue q11EdgeS003G026082E0LogK_exact q11EdgeS003G026082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G026082E0LogArgument = N3.frac (577388143764352250334635035440895670084081) (102983329623854696771278350610002025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (102983329623854696771278350610002025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 102983329623854696771278350610002024999999 rfl
  have hInt7 : (0 : Int) * 102983329623854696771278350610002025000000 < (577388143764352250334635035440895670084081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 577388143764352250334635035440895670084080 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G026082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G026082E0LogPositive.lo = N3.frac (1895500438551) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G026082E0LogPositive.hi = N3.frac (947750219627) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G026082E0LogValue.lo = N3.frac (1895500438551) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G026082E0LogValue.hi = N3.frac (947750219627) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1895500438551 : Int) * 1099511627776 = (1895500438551 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G026082E0LogPositive.lo = q11EdgeS003G026082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (947750219627 : Int) * 549755813888 = (947750219627 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G026082E0LogPositive.hi = q11EdgeS003G026082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G026082E0AtanMagnitude : Rat := ((750736794241190338009 : Rat) / 117398507387500000000)
def q11EdgeS003G026082E0AtanReduced : Rat := ((117398507387500000000 : Rat) / 750736794241190338009)
def q11EdgeS003G026082E0AtanRatio : Rat := ((-281142764691190338009 : Rat) / 3120345684352261352036)
def q11EdgeS003G026082E0AtanDown : Rat := ((-99065863245 : Rat) / 1099511627776)
def q11EdgeS003G026082E0AtanUp : Rat := ((-24766465811 : Rat) / 274877906944)
def q11EdgeS003G026082E0AtanIndex : Nat := 1
theorem q11EdgeS003G026082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G026082E0AtanArgument = q11EdgeS003G026082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS003G026082E0AtanArgument = N3.frac (750736794241190338009) (117398507387500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (117398507387500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 117398507387499999999 rfl
  have hInt5 : (0 : Int) * 117398507387500000000 ≤ (750736794241190338009 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 750736794241190338009 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G026082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G026082E0AtanMagnitude = N3.frac (750736794241190338009) (117398507387500000000) := rfl
  have hInt8 : (117398507387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (117398507387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (750736794241190338009 : Int) * 117398507387500000000 = (750736794241190338009 : Int) * 117398507387500000000 := rfl
  have hBridge11 : q11EdgeS003G026082E0AtanArgument = q11EdgeS003G026082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G026082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS003G026082E0AtanMagnitude = q11EdgeS003G026082E0AtanReduced := by
  have hBridge1 : q11EdgeS003G026082E0AtanMagnitude = N3.frac (750736794241190338009) (117398507387500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (117398507387500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 117398507387499999999 rfl
  have hInt5 : (1 : Int) * 117398507387500000000 < (750736794241190338009 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 633338286853690338008 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G026082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (117398507387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (750736794241190338009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (750736794241190338009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 117398507387500000000 * (750736794241190338009 : Int) = (117398507387500000000 : Int) * 1 * (750736794241190338009 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G026082E0AtanMagnitude) = N3.frac (117398507387500000000) (750736794241190338009) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G026082E0AtanReduced = N3.frac (117398507387500000000) (750736794241190338009) := rfl
  have hInt14 : (750736794241190338009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (750736794241190338009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (117398507387500000000 : Int) * 750736794241190338009 = (117398507387500000000 : Int) * 750736794241190338009 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G026082E0AtanMagnitude) = q11EdgeS003G026082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G026082E0AtanIndex_exact : atIdx q11EdgeS003G026082E0AtanReduced = q11EdgeS003G026082E0AtanIndex := by
  have hBridge1 : q11EdgeS003G026082E0AtanReduced = N3.frac (117398507387500000000) (750736794241190338009) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (750736794241190338009 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 750736794241190338008 rfl
  have hInt12 : (1 : Int) * 750736794241190338009 ≤ (117398507387500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 188451264858809661991 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G026082E0AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (750736794241190338009 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 750736794241190338008 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (117398507387500000000 : Int) * 8 < (3 : Int) * 750736794241190338009 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1313022323623571014026 rfl
  have hBridge25 : q11EdgeS003G026082E0AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G026082E0AtanIndex]
theorem q11EdgeS003G026082E0AtanRatio_exact : (q11EdgeS003G026082E0AtanReduced - (q11EdgeS003G026082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS003G026082E0AtanReduced * ((q11EdgeS003G026082E0AtanIndex : Rat) / 4)) = q11EdgeS003G026082E0AtanRatio := by
  have hBridge1 : q11EdgeS003G026082E0AtanReduced = N3.frac (117398507387500000000) (750736794241190338009) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G026082E0AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G026082E0AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G026082E0AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G026082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (750736794241190338009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3002947176964761352036 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((117398507387500000000 : Int) * 4 - (1 : Int) * 750736794241190338009) * (3002947176964761352036 : Int) = (-281142764691190338009 : Int) * 750736794241190338009 * 4 := rfl
  have hBridge16 : (q11EdgeS003G026082E0AtanReduced - ((q11EdgeS003G026082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (-281142764691190338009) (3002947176964761352036) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (750736794241190338009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (750736794241190338009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (117398507387500000000 : Int) * (1 : Int) * (750736794241190338009 : Int) = (29349626846875000000 : Int) * 750736794241190338009 * 4 := rfl
  have hBridge22 : (q11EdgeS003G026082E0AtanReduced * ((q11EdgeS003G026082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (29349626846875000000) (750736794241190338009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (750736794241190338009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (750736794241190338009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 750736794241190338009 + (29349626846875000000 : Int) * 1) * (750736794241190338009 : Int) = (780086421088065338009 : Int) * 1 * 750736794241190338009 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G026082E0AtanReduced * ((q11EdgeS003G026082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (780086421088065338009) (750736794241190338009) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3002947176964761352036 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (750736794241190338009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3120345684352261352036 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (780086421088065338009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-281142764691190338009 : Int) * 750736794241190338009 * (3120345684352261352036 : Int) = (-281142764691190338009 : Int) * 3002947176964761352036 * (780086421088065338009 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G026082E0AtanReduced - ((q11EdgeS003G026082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G026082E0AtanReduced * ((q11EdgeS003G026082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-281142764691190338009) (3120345684352261352036) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G026082E0AtanRatio = N3.frac (-281142764691190338009) (3120345684352261352036) := rfl
  have hInt35 : (3120345684352261352036 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3120345684352261352036 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-281142764691190338009 : Int) * 3120345684352261352036 = (-281142764691190338009 : Int) * 3120345684352261352036 := rfl
  have hBridge38 : ((q11EdgeS003G026082E0AtanReduced - ((q11EdgeS003G026082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G026082E0AtanReduced * ((q11EdgeS003G026082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G026082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G026082E0AtanDown_exact : rdn q11EdgeS003G026082E0AtanRatio = q11EdgeS003G026082E0AtanDown := by
  have hBridge1 : q11EdgeS003G026082E0AtanRatio = N3.frac (-281142764691190338009) (3120345684352261352036) := rfl
  have hInt2 : 0 < (3120345684352261352036 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-99065863245 : Int) * 3120345684352261352036 ≤ (-281142764691190338009 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 111432995977945378836 rfl
  have hInt4 : (-281142764691190338009 : Int) * 1099511627776 < ((-99065863245 : Int)+1) * 3120345684352261352036 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3008912688374315973199 rfl
  have hBridge5 : (rdn q11EdgeS003G026082E0AtanRatio) = N3.frac (-99065863245) 1099511627776 := root129_rdn_cert (-99065863245 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G026082E0AtanDown = N3.frac (-99065863245) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-99065863245 : Int) * 1099511627776 = (-99065863245 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G026082E0AtanRatio) = q11EdgeS003G026082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G026082E0AtanUp_exact : rup q11EdgeS003G026082E0AtanRatio = q11EdgeS003G026082E0AtanUp := by
  have hBridge1 : q11EdgeS003G026082E0AtanRatio = N3.frac (-281142764691190338009) (3120345684352261352036) := rfl
  have hInt2 : 0 < (3120345684352261352036 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-99065863244 : Int)-1) * 3120345684352261352036 < (-281142764691190338009 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 111432995977945378835 rfl
  have hInt4 : (-281142764691190338009 : Int) * 1099511627776 ≤ (-99065863244 : Int) * 3120345684352261352036 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3008912688374315973200 rfl
  have hBridge5 : (rup q11EdgeS003G026082E0AtanRatio) = N3.frac (-99065863244) 1099511627776 := root129_rup_cert (-99065863244 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G026082E0AtanUp = N3.frac (-24766465811) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-99065863244 : Int) * 274877906944 = (-24766465811 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G026082E0AtanRatio) = q11EdgeS003G026082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G026082E0AtanH0 : Rat := ((198297804250829358809481726018856581506576852455218215160357013837850181316433693481784076609029683605736339305204020734977 : Rat) / (77 * 2 ^ 400))
def q11EdgeS003G026082E0AtanH1 : Rat := ((163674513715226964029054770425488837879200110008459247163655543299944796584231352001870534371542197 : Rat) / (231 * 2 ^ 320))
def q11EdgeS003G026082E0AtanH2 : Rat := ((135263293498131635511187242423147161955877781954614062932066502521416333877 : Rat) / (385 * 2 ^ 240))
def q11EdgeS003G026082E0AtanH3 : Rat := ((15975685234731687148086856042414961389212877393911 : Rat) / (77 * 2 ^ 160))
def q11EdgeS003G026082E0AtanH4 : Rat := ((13209857608416627544397711 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G026082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G026082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G026082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G026082E0AtanP1 : Rat := ((9814045260477041930025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G026082E0AtanP2 : Rat := ((96315484374691889784593774866001976996500625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G026082E0AtanP3 : Rat := ((945244522937995529458330706616751033365813914230163810821118765625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G026082E0AtanP4 : Rat := ((9276672530331517571349622609562199938703044841944326738111894486065097663483495625390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G026082E0AtanP5 : Rat := ((91041684079297598017789723069486563597321836657695006214803542131335418645788924987773883647557488144541015625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G026082E0AtanP6 : Rat := ((893487208144278756641789068671560283883663057229217234148327865517756914295359068378186361378040680085959560291730089761523681640625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G026082E0AtanH6_exact : hsum (-q11EdgeS003G026082E0AtanDown ^ 2) 6 0 = q11EdgeS003G026082E0AtanH6 := by
  have hBridge1 : q11EdgeS003G026082E0AtanDown = N3.frac (-99065863245) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-99065863245 : Int) * (-99065863245 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9814045260477041930025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G026082E0AtanDown * q11EdgeS003G026082E0AtanDown) = N3.frac (9814045260477041930025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082E0AtanDown ^ 2) = (q11EdgeS003G026082E0AtanDown * q11EdgeS003G026082E0AtanDown) := pow_two q11EdgeS003G026082E0AtanDown
  have hBridge8 : (q11EdgeS003G026082E0AtanDown ^ 2) = N3.frac (9814045260477041930025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G026082E0AtanDown ^ 2)) = N3.frac (-9814045260477041930025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9814045260477041930025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G026082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G026082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G026082E0AtanH5_exact : hsum (-q11EdgeS003G026082E0AtanDown ^ 2) 5 1 = q11EdgeS003G026082E0AtanH5 := by
  have hBridge1 : q11EdgeS003G026082E0AtanDown = N3.frac (-99065863245) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-99065863245 : Int) * (-99065863245 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9814045260477041930025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G026082E0AtanDown * q11EdgeS003G026082E0AtanDown) = N3.frac (9814045260477041930025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082E0AtanDown ^ 2) = (q11EdgeS003G026082E0AtanDown * q11EdgeS003G026082E0AtanDown) := pow_two q11EdgeS003G026082E0AtanDown
  have hBridge8 : (q11EdgeS003G026082E0AtanDown ^ 2) = N3.frac (9814045260477041930025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G026082E0AtanDown ^ 2)) = N3.frac (-9814045260477041930025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9814045260477041930025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G026082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G026082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-9814045260477041930025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G026082E0AtanDown ^ 2)) * q11EdgeS003G026082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G026082E0AtanDown ^ 2)) * q11EdgeS003G026082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G026082E0AtanDown ^ 2)) * q11EdgeS003G026082E0AtanH6)) = q11EdgeS003G026082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G026082E0AtanDown ^ 2) 5 0 q11EdgeS003G026082E0AtanH6 q11EdgeS003G026082E0AtanH5 q11EdgeS003G026082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ce296e4b196130ab : q11EdgeS003G026082E0AtanH4 = N3.frac (13209857608416627544397711) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G026082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082E0AtanH4_exact : hsum (-q11EdgeS003G026082E0AtanDown ^ 2) 4 2 = q11EdgeS003G026082E0AtanH4 := by
  have hBridge1 : q11EdgeS003G026082E0AtanDown = N3.frac (-99065863245) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-99065863245 : Int) * (-99065863245 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9814045260477041930025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G026082E0AtanDown * q11EdgeS003G026082E0AtanDown) = N3.frac (9814045260477041930025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082E0AtanDown ^ 2) = (q11EdgeS003G026082E0AtanDown * q11EdgeS003G026082E0AtanDown) := pow_two q11EdgeS003G026082E0AtanDown
  have hBridge8 : (q11EdgeS003G026082E0AtanDown ^ 2) = N3.frac (9814045260477041930025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G026082E0AtanDown ^ 2)) = N3.frac (-9814045260477041930025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9814045260477041930025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G026082E0AtanH4 = N3.frac (13209857608416627544397711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ce296e4b196130ab
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G026082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-9814045260477041930025 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-9814045260477041930025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G026082E0AtanDown ^ 2)) * q11EdgeS003G026082E0AtanH5) = N3.frac (-9814045260477041930025) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-9814045260477041930025 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13209857608416627544397711 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G026082E0AtanDown ^ 2)) * q11EdgeS003G026082E0AtanH5)) = N3.frac (13209857608416627544397711) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13209857608416627544397711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13209857608416627544397711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G026082E0AtanDown ^ 2)) * q11EdgeS003G026082E0AtanH5)) = q11EdgeS003G026082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G026082E0AtanDown ^ 2) 4 1 q11EdgeS003G026082E0AtanH5 q11EdgeS003G026082E0AtanH4 q11EdgeS003G026082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_52aee2ed5daa5042 : q11EdgeS003G026082E0AtanH3 = N3.frac (15975685234731687148086856042414961389212877393911) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G026082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082E0AtanH3_exact : hsum (-q11EdgeS003G026082E0AtanDown ^ 2) 3 3 = q11EdgeS003G026082E0AtanH3 := by
  have hBridge1 : q11EdgeS003G026082E0AtanDown = N3.frac (-99065863245) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-99065863245 : Int) * (-99065863245 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9814045260477041930025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G026082E0AtanDown * q11EdgeS003G026082E0AtanDown) = N3.frac (9814045260477041930025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082E0AtanDown ^ 2) = (q11EdgeS003G026082E0AtanDown * q11EdgeS003G026082E0AtanDown) := pow_two q11EdgeS003G026082E0AtanDown
  have hBridge8 : (q11EdgeS003G026082E0AtanDown ^ 2) = N3.frac (9814045260477041930025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G026082E0AtanDown ^ 2)) = N3.frac (-9814045260477041930025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9814045260477041930025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G026082E0AtanH3 = N3.frac (15975685234731687148086856042414961389212877393911) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_52aee2ed5daa5042
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G026082E0AtanH4 = N3.frac (13209857608416627544397711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ce296e4b196130ab
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-9814045260477041930025 : Int) * (13209857608416627544397711 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-14404682272606421736239588209164546714625796975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G026082E0AtanDown ^ 2)) * q11EdgeS003G026082E0AtanH4) = N3.frac (-14404682272606421736239588209164546714625796975) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-14404682272606421736239588209164546714625796975 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15975685234731687148086856042414961389212877393911 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G026082E0AtanDown ^ 2)) * q11EdgeS003G026082E0AtanH4)) = N3.frac (15975685234731687148086856042414961389212877393911) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15975685234731687148086856042414961389212877393911 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15975685234731687148086856042414961389212877393911 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G026082E0AtanDown ^ 2)) * q11EdgeS003G026082E0AtanH4)) = q11EdgeS003G026082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G026082E0AtanDown ^ 2) 3 2 q11EdgeS003G026082E0AtanH4 q11EdgeS003G026082E0AtanH3 q11EdgeS003G026082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a4b9e31c30822b57 : q11EdgeS003G026082E0AtanH2 = N3.frac (135263293498131635511187242423147161955877781954614062932066502521416333877) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G026082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082E0AtanH2_exact : hsum (-q11EdgeS003G026082E0AtanDown ^ 2) 2 4 = q11EdgeS003G026082E0AtanH2 := by
  have hBridge1 : q11EdgeS003G026082E0AtanDown = N3.frac (-99065863245) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-99065863245 : Int) * (-99065863245 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9814045260477041930025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G026082E0AtanDown * q11EdgeS003G026082E0AtanDown) = N3.frac (9814045260477041930025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082E0AtanDown ^ 2) = (q11EdgeS003G026082E0AtanDown * q11EdgeS003G026082E0AtanDown) := pow_two q11EdgeS003G026082E0AtanDown
  have hBridge8 : (q11EdgeS003G026082E0AtanDown ^ 2) = N3.frac (9814045260477041930025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G026082E0AtanDown ^ 2)) = N3.frac (-9814045260477041930025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9814045260477041930025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G026082E0AtanH2 = N3.frac (135263293498131635511187242423147161955877781954614062932066502521416333877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a4b9e31c30822b57
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G026082E0AtanH3 = N3.frac (15975685234731687148086856042414961389212877393911) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_52aee2ed5daa5042
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-9814045260477041930025 : Int) * (15975685234731687148086856042414961389212877393911 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-156786097960791573345333026811512752567695620961719368659434995623077775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G026082E0AtanDown ^ 2)) * q11EdgeS003G026082E0AtanH3) = N3.frac (-156786097960791573345333026811512752567695620961719368659434995623077775) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-156786097960791573345333026811512752567695620961719368659434995623077775 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135263293498131635511187242423147161955877781954614062932066502521416333877 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G026082E0AtanDown ^ 2)) * q11EdgeS003G026082E0AtanH3)) = N3.frac (135263293498131635511187242423147161955877781954614062932066502521416333877) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135263293498131635511187242423147161955877781954614062932066502521416333877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135263293498131635511187242423147161955877781954614062932066502521416333877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G026082E0AtanDown ^ 2)) * q11EdgeS003G026082E0AtanH3)) = q11EdgeS003G026082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G026082E0AtanDown ^ 2) 2 3 q11EdgeS003G026082E0AtanH3 q11EdgeS003G026082E0AtanH2 q11EdgeS003G026082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_4d1aee9b3f4e0166 : q11EdgeS003G026082E0AtanH1 = N3.frac (163674513715226964029054770425488837879200110008459247163655543299944796584231352001870534371542197) (((231 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G026082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082E0AtanH1_exact : hsum (-q11EdgeS003G026082E0AtanDown ^ 2) 1 5 = q11EdgeS003G026082E0AtanH1 := by
  have hBridge1 : q11EdgeS003G026082E0AtanDown = N3.frac (-99065863245) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-99065863245 : Int) * (-99065863245 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9814045260477041930025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G026082E0AtanDown * q11EdgeS003G026082E0AtanDown) = N3.frac (9814045260477041930025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082E0AtanDown ^ 2) = (q11EdgeS003G026082E0AtanDown * q11EdgeS003G026082E0AtanDown) := pow_two q11EdgeS003G026082E0AtanDown
  have hBridge8 : (q11EdgeS003G026082E0AtanDown ^ 2) = N3.frac (9814045260477041930025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G026082E0AtanDown ^ 2)) = N3.frac (-9814045260477041930025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9814045260477041930025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G026082E0AtanH1 = N3.frac (163674513715226964029054770425488837879200110008459247163655543299944796584231352001870534371542197) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4d1aee9b3f4e0166
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G026082E0AtanH2 = N3.frac (135263293498131635511187242423147161955877781954614062932066502521416333877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a4b9e31c30822b57
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-9814045260477041930025 : Int) * (135263293498131635511187242423147161955877781954614062932066502521416333877 : Int) * (((77 * 2 ^ 320 : Nat) : Int) : Int) = (-265496016894370771787300316522224981736046071001005374088886834122040766959323449965848774191385 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G026082E0AtanDown ^ 2)) * q11EdgeS003G026082E0AtanH2) = N3.frac (-265496016894370771787300316522224981736046071001005374088886834122040766959323449965848774191385) (((77 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 320 : Nat) : Int) + (-265496016894370771787300316522224981736046071001005374088886834122040766959323449965848774191385 : Int) * 3) * (((231 * 2 ^ 320 : Nat) : Int) : Int) = (163674513715226964029054770425488837879200110008459247163655543299944796584231352001870534371542197 : Int) * 3 * ((77 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G026082E0AtanDown ^ 2)) * q11EdgeS003G026082E0AtanH2)) = N3.frac (163674513715226964029054770425488837879200110008459247163655543299944796584231352001870534371542197) (((231 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (163674513715226964029054770425488837879200110008459247163655543299944796584231352001870534371542197 : Int) * ((231 * 2 ^ 320 : Nat) : Int) = (163674513715226964029054770425488837879200110008459247163655543299944796584231352001870534371542197 : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G026082E0AtanDown ^ 2)) * q11EdgeS003G026082E0AtanH2)) = q11EdgeS003G026082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G026082E0AtanDown ^ 2) 1 4 q11EdgeS003G026082E0AtanH2 q11EdgeS003G026082E0AtanH1 q11EdgeS003G026082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d9f1c1cd1f9dd5b3 : q11EdgeS003G026082E0AtanH0 = N3.frac (198297804250829358809481726018856581506576852455218215160357013837850181316433693481784076609029683605736339305204020734977) (((77 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G026082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082E0AtanH0_exact : hsum (-q11EdgeS003G026082E0AtanDown ^ 2) 0 6 = q11EdgeS003G026082E0AtanH0 := by
  have hBridge1 : q11EdgeS003G026082E0AtanDown = N3.frac (-99065863245) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-99065863245 : Int) * (-99065863245 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9814045260477041930025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G026082E0AtanDown * q11EdgeS003G026082E0AtanDown) = N3.frac (9814045260477041930025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082E0AtanDown ^ 2) = (q11EdgeS003G026082E0AtanDown * q11EdgeS003G026082E0AtanDown) := pow_two q11EdgeS003G026082E0AtanDown
  have hBridge8 : (q11EdgeS003G026082E0AtanDown ^ 2) = N3.frac (9814045260477041930025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G026082E0AtanDown ^ 2)) = N3.frac (-9814045260477041930025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9814045260477041930025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G026082E0AtanH0 = N3.frac (198297804250829358809481726018856581506576852455218215160357013837850181316433693481784076609029683605736339305204020734977) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d9f1c1cd1f9dd5b3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G026082E0AtanH1 = N3.frac (163674513715226964029054770425488837879200110008459247163655543299944796584231352001870534371542197) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4d1aee9b3f4e0166
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-9814045260477041930025 : Int) * (163674513715226964029054770425488837879200110008459247163655543299944796584231352001870534371542197 : Int) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (-535436361862602594024050225375332816810493592631995327603756615779685578863078504698615593540929414828204936697536254975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G026082E0AtanDown ^ 2)) * q11EdgeS003G026082E0AtanH1) = N3.frac (-535436361862602594024050225375332816810493592631995327603756615779685578863078504698615593540929414828204936697536254975) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 400 : Nat) : Int) + (-535436361862602594024050225375332816810493592631995327603756615779685578863078504698615593540929414828204936697536254975 : Int) * 1) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (198297804250829358809481726018856581506576852455218215160357013837850181316433693481784076609029683605736339305204020734977 : Int) * 1 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G026082E0AtanDown ^ 2)) * q11EdgeS003G026082E0AtanH1)) = N3.frac (198297804250829358809481726018856581506576852455218215160357013837850181316433693481784076609029683605736339305204020734977) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (198297804250829358809481726018856581506576852455218215160357013837850181316433693481784076609029683605736339305204020734977 : Int) * ((77 * 2 ^ 400 : Nat) : Int) = (198297804250829358809481726018856581506576852455218215160357013837850181316433693481784076609029683605736339305204020734977 : Int) * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G026082E0AtanDown ^ 2)) * q11EdgeS003G026082E0AtanH1)) = q11EdgeS003G026082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G026082E0AtanDown ^ 2) 0 5 q11EdgeS003G026082E0AtanH1 q11EdgeS003G026082E0AtanH0 q11EdgeS003G026082E0AtanH1_exact hBridge33
theorem q11EdgeS003G026082E0AtanP0_exact : (q11EdgeS003G026082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G026082E0AtanP0 := by
  have hBridge1 : q11EdgeS003G026082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G026082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_fad4b717a418b1f8 : q11EdgeS003G026082E0AtanP1 = N3.frac (9814045260477041930025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G026082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082E0AtanP1_exact : (q11EdgeS003G026082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G026082E0AtanP1 := by
  have hBridge1 : q11EdgeS003G026082E0AtanP1 = N3.frac (9814045260477041930025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fad4b717a418b1f8
  have hBridge2 : q11EdgeS003G026082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G026082E0AtanDown = N3.frac (-99065863245) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-99065863245 : Int) * (-99065863245 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9814045260477041930025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G026082E0AtanDown * q11EdgeS003G026082E0AtanDown) = N3.frac (9814045260477041930025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082E0AtanDown ^ 2) = (q11EdgeS003G026082E0AtanDown * q11EdgeS003G026082E0AtanDown) := pow_two q11EdgeS003G026082E0AtanDown
  have hBridge10 : (q11EdgeS003G026082E0AtanDown ^ 2) = N3.frac (9814045260477041930025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (9814045260477041930025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9814045260477041930025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G026082E0AtanP0 * (q11EdgeS003G026082E0AtanDown ^ 2)) = N3.frac (9814045260477041930025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9814045260477041930025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (9814045260477041930025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G026082E0AtanP0 * (q11EdgeS003G026082E0AtanDown ^ 2)) = q11EdgeS003G026082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082E0AtanDown ^ 2) 0 q11EdgeS003G026082E0AtanP0 q11EdgeS003G026082E0AtanP1 q11EdgeS003G026082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d21e85b9ec970f62 : q11EdgeS003G026082E0AtanP2 = N3.frac (96315484374691889784593774866001976996500625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G026082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082E0AtanP2_exact : (q11EdgeS003G026082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G026082E0AtanP2 := by
  have hBridge1 : q11EdgeS003G026082E0AtanP2 = N3.frac (96315484374691889784593774866001976996500625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d21e85b9ec970f62
  have hBridge2 : q11EdgeS003G026082E0AtanP1 = N3.frac (9814045260477041930025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fad4b717a418b1f8
  have hBridge3 : q11EdgeS003G026082E0AtanDown = N3.frac (-99065863245) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-99065863245 : Int) * (-99065863245 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9814045260477041930025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G026082E0AtanDown * q11EdgeS003G026082E0AtanDown) = N3.frac (9814045260477041930025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082E0AtanDown ^ 2) = (q11EdgeS003G026082E0AtanDown * q11EdgeS003G026082E0AtanDown) := pow_two q11EdgeS003G026082E0AtanDown
  have hBridge10 : (q11EdgeS003G026082E0AtanDown ^ 2) = N3.frac (9814045260477041930025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9814045260477041930025 : Int) * (9814045260477041930025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (96315484374691889784593774866001976996500625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G026082E0AtanP1 * (q11EdgeS003G026082E0AtanDown ^ 2)) = N3.frac (96315484374691889784593774866001976996500625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (96315484374691889784593774866001976996500625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (96315484374691889784593774866001976996500625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G026082E0AtanP1 * (q11EdgeS003G026082E0AtanDown ^ 2)) = q11EdgeS003G026082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082E0AtanDown ^ 2) 1 q11EdgeS003G026082E0AtanP1 q11EdgeS003G026082E0AtanP2 q11EdgeS003G026082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ca18541a2d9b29e3 : q11EdgeS003G026082E0AtanP3 = N3.frac (945244522937995529458330706616751033365813914230163810821118765625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G026082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082E0AtanP3_exact : (q11EdgeS003G026082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G026082E0AtanP3 := by
  have hBridge1 : q11EdgeS003G026082E0AtanP3 = N3.frac (945244522937995529458330706616751033365813914230163810821118765625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ca18541a2d9b29e3
  have hBridge2 : q11EdgeS003G026082E0AtanP2 = N3.frac (96315484374691889784593774866001976996500625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d21e85b9ec970f62
  have hBridge3 : q11EdgeS003G026082E0AtanDown = N3.frac (-99065863245) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-99065863245 : Int) * (-99065863245 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9814045260477041930025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G026082E0AtanDown * q11EdgeS003G026082E0AtanDown) = N3.frac (9814045260477041930025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082E0AtanDown ^ 2) = (q11EdgeS003G026082E0AtanDown * q11EdgeS003G026082E0AtanDown) := pow_two q11EdgeS003G026082E0AtanDown
  have hBridge10 : (q11EdgeS003G026082E0AtanDown ^ 2) = N3.frac (9814045260477041930025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (96315484374691889784593774866001976996500625 : Int) * (9814045260477041930025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (945244522937995529458330706616751033365813914230163810821118765625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G026082E0AtanP2 * (q11EdgeS003G026082E0AtanDown ^ 2)) = N3.frac (945244522937995529458330706616751033365813914230163810821118765625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (945244522937995529458330706616751033365813914230163810821118765625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (945244522937995529458330706616751033365813914230163810821118765625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G026082E0AtanP2 * (q11EdgeS003G026082E0AtanDown ^ 2)) = q11EdgeS003G026082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082E0AtanDown ^ 2) 2 q11EdgeS003G026082E0AtanP2 q11EdgeS003G026082E0AtanP3 q11EdgeS003G026082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a3b181c3e1f4ea47 : q11EdgeS003G026082E0AtanP4 = N3.frac (9276672530331517571349622609562199938703044841944326738111894486065097663483495625390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G026082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082E0AtanP4_exact : (q11EdgeS003G026082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G026082E0AtanP4 := by
  have hBridge1 : q11EdgeS003G026082E0AtanP4 = N3.frac (9276672530331517571349622609562199938703044841944326738111894486065097663483495625390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a3b181c3e1f4ea47
  have hBridge2 : q11EdgeS003G026082E0AtanP3 = N3.frac (945244522937995529458330706616751033365813914230163810821118765625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ca18541a2d9b29e3
  have hBridge3 : q11EdgeS003G026082E0AtanDown = N3.frac (-99065863245) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-99065863245 : Int) * (-99065863245 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9814045260477041930025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G026082E0AtanDown * q11EdgeS003G026082E0AtanDown) = N3.frac (9814045260477041930025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082E0AtanDown ^ 2) = (q11EdgeS003G026082E0AtanDown * q11EdgeS003G026082E0AtanDown) := pow_two q11EdgeS003G026082E0AtanDown
  have hBridge10 : (q11EdgeS003G026082E0AtanDown ^ 2) = N3.frac (9814045260477041930025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (945244522937995529458330706616751033365813914230163810821118765625 : Int) * (9814045260477041930025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (9276672530331517571349622609562199938703044841944326738111894486065097663483495625390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G026082E0AtanP3 * (q11EdgeS003G026082E0AtanDown ^ 2)) = N3.frac (9276672530331517571349622609562199938703044841944326738111894486065097663483495625390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9276672530331517571349622609562199938703044841944326738111894486065097663483495625390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (9276672530331517571349622609562199938703044841944326738111894486065097663483495625390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G026082E0AtanP3 * (q11EdgeS003G026082E0AtanDown ^ 2)) = q11EdgeS003G026082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082E0AtanDown ^ 2) 3 q11EdgeS003G026082E0AtanP3 q11EdgeS003G026082E0AtanP4 q11EdgeS003G026082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_567dedaa889912b0 : q11EdgeS003G026082E0AtanP5 = N3.frac (91041684079297598017789723069486563597321836657695006214803542131335418645788924987773883647557488144541015625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G026082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082E0AtanP5_exact : (q11EdgeS003G026082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G026082E0AtanP5 := by
  have hBridge1 : q11EdgeS003G026082E0AtanP5 = N3.frac (91041684079297598017789723069486563597321836657695006214803542131335418645788924987773883647557488144541015625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_567dedaa889912b0
  have hBridge2 : q11EdgeS003G026082E0AtanP4 = N3.frac (9276672530331517571349622609562199938703044841944326738111894486065097663483495625390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a3b181c3e1f4ea47
  have hBridge3 : q11EdgeS003G026082E0AtanDown = N3.frac (-99065863245) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-99065863245 : Int) * (-99065863245 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9814045260477041930025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G026082E0AtanDown * q11EdgeS003G026082E0AtanDown) = N3.frac (9814045260477041930025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082E0AtanDown ^ 2) = (q11EdgeS003G026082E0AtanDown * q11EdgeS003G026082E0AtanDown) := pow_two q11EdgeS003G026082E0AtanDown
  have hBridge10 : (q11EdgeS003G026082E0AtanDown ^ 2) = N3.frac (9814045260477041930025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9276672530331517571349622609562199938703044841944326738111894486065097663483495625390625 : Int) * (9814045260477041930025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (91041684079297598017789723069486563597321836657695006214803542131335418645788924987773883647557488144541015625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G026082E0AtanP4 * (q11EdgeS003G026082E0AtanDown ^ 2)) = N3.frac (91041684079297598017789723069486563597321836657695006214803542131335418645788924987773883647557488144541015625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (91041684079297598017789723069486563597321836657695006214803542131335418645788924987773883647557488144541015625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (91041684079297598017789723069486563597321836657695006214803542131335418645788924987773883647557488144541015625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G026082E0AtanP4 * (q11EdgeS003G026082E0AtanDown ^ 2)) = q11EdgeS003G026082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082E0AtanDown ^ 2) 4 q11EdgeS003G026082E0AtanP4 q11EdgeS003G026082E0AtanP5 q11EdgeS003G026082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d47f21b87152deca : q11EdgeS003G026082E0AtanP6 = N3.frac (893487208144278756641789068671560283883663057229217234148327865517756914295359068378186361378040680085959560291730089761523681640625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G026082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082E0AtanP6_exact : (q11EdgeS003G026082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G026082E0AtanP6 := by
  have hBridge1 : q11EdgeS003G026082E0AtanP6 = N3.frac (893487208144278756641789068671560283883663057229217234148327865517756914295359068378186361378040680085959560291730089761523681640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d47f21b87152deca
  have hBridge2 : q11EdgeS003G026082E0AtanP5 = N3.frac (91041684079297598017789723069486563597321836657695006214803542131335418645788924987773883647557488144541015625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_567dedaa889912b0
  have hBridge3 : q11EdgeS003G026082E0AtanDown = N3.frac (-99065863245) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-99065863245 : Int) * (-99065863245 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9814045260477041930025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G026082E0AtanDown * q11EdgeS003G026082E0AtanDown) = N3.frac (9814045260477041930025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082E0AtanDown ^ 2) = (q11EdgeS003G026082E0AtanDown * q11EdgeS003G026082E0AtanDown) := pow_two q11EdgeS003G026082E0AtanDown
  have hBridge10 : (q11EdgeS003G026082E0AtanDown ^ 2) = N3.frac (9814045260477041930025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (91041684079297598017789723069486563597321836657695006214803542131335418645788924987773883647557488144541015625 : Int) * (9814045260477041930025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (893487208144278756641789068671560283883663057229217234148327865517756914295359068378186361378040680085959560291730089761523681640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G026082E0AtanP5 * (q11EdgeS003G026082E0AtanDown ^ 2)) = N3.frac (893487208144278756641789068671560283883663057229217234148327865517756914295359068378186361378040680085959560291730089761523681640625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (893487208144278756641789068671560283883663057229217234148327865517756914295359068378186361378040680085959560291730089761523681640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (893487208144278756641789068671560283883663057229217234148327865517756914295359068378186361378040680085959560291730089761523681640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G026082E0AtanP5 * (q11EdgeS003G026082E0AtanDown ^ 2)) = q11EdgeS003G026082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082E0AtanDown ^ 2) 5 q11EdgeS003G026082E0AtanP5 q11EdgeS003G026082E0AtanP6 q11EdgeS003G026082E0AtanP5_exact hBridge19
def q11EdgeS003G026082E0AtanSeries : QI := ⟨((-308734340692357445295869416546506797260597097905814246432230106541503057285652292301733319355073511527844443114249174191509940717185660621061470838602651430745 : Rat) / (1001 * 2 ^ 520)), ((-308734340689218943828440838915585484780429448917204684870767232670050014718642191243105760436374142020519207877443233293902165714399295128731434447694160433319 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS003G026082E0AtanShifted : QI := ⟨((254140377279263079976033757700418949453048860194776831367205943725278101707219846036065866770231421565211913096396827468038305681113976631083648526492422666297009168244896211 : Rat) / (477313995361328125 * 2 ^ 520)), ((254140377280759634100055402335005308860886027786105469525980118704915481964737641113042780053236384112275701241990497791953810427784336162116780841601774471927877413522017837 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS003G026082E0AtanPositive : QI := ⟨((2319345509214851135896941111872261186353495395984108592461551250925375312944673653621246769691195543830688390535548734920293880178852563327561416044910997099570447001160872403 : Rat) / (477313995361328125 * 2 ^ 520)), ((2319345509216347690029154416503107640791040570791748297498747572625235462837873385346884257799703204451347562087187980397479478852552141936295114544526427101317269886730407469 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS003G026082E0AtanValue : QI := ⟨((1556551027127 : Rat) / 1099511627776), ((1556551027129 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_674008d599944506 : q11EdgeS003G026082E0AtanSeries.lo = N3.frac (-308734340692357445295869416546506797260597097905814246432230106541503057285652292301733319355073511527844443114249174191509940717185660621061470838602651430745) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G026082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7d9e9d01699df2b6 : q11EdgeS003G026082E0AtanSeries.hi = N3.frac (-308734340689218943828440838915585484780429448917204684870767232670050014718642191243105760436374142020519207877443233293902165714399295128731434447694160433319) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G026082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082E0AtanSeries_exact : atser q11EdgeS003G026082E0AtanRatio = q11EdgeS003G026082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G026082E0AtanRatio q11EdgeS003G026082E0AtanDown q11EdgeS003G026082E0AtanUp q11EdgeS003G026082E0AtanH0 q11EdgeS003G026082E0AtanP6 q11EdgeS003G026082E0AtanSeries
    q11EdgeS003G026082E0AtanDown_exact q11EdgeS003G026082E0AtanUp_exact q11EdgeS003G026082E0AtanH0_exact q11EdgeS003G026082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G026082E0AtanDown = N3.frac (-99065863245) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G026082E0AtanUp = N3.frac (-24766465811) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G026082E0AtanH0 = N3.frac (198297804250829358809481726018856581506576852455218215160357013837850181316433693481784076609029683605736339305204020734977) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d9f1c1cd1f9dd5b3
  have hBridge7 : q11EdgeS003G026082E0AtanP6 = N3.frac (893487208144278756641789068671560283883663057229217234148327865517756914295359068378186361378040680085959560291730089761523681640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d47f21b87152deca
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-99065863245 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99065863244 rfl
  have hBridge11 : q11EdgeS003G026082E0AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (-99065863245 : Int) * (198297804250829358809481726018856581506576852455218215160357013837850181316433693481784076609029683605736339305204020734977 : Int) * (((77 * 2 ^ 440 : Nat) : Int) : Int) = (-19644543157696440937651152679110604394798738533411190189708913678237038667092274349576669231968737968231494687136259834955375870220365 : Int) * 1099511627776 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G026082E0AtanDown * q11EdgeS003G026082E0AtanH0) = N3.frac (-19644543157696440937651152679110604394798738533411190189708913678237038667092274349576669231968737968231494687136259834955375870220365) (((77 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G026082E0AtanDown) = N3.frac (99065863245) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-99065863245) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (99065863245 : Int) * (893487208144278756641789068671560283883663057229217234148327865517756914295359068378186361378040680085959560291730089761523681640625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (88514081573177969534634111329152704903992341917128243136535392370804857590737227006124014017401127759442464644460865376766679708239073486328125 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G026082E0AtanDown) * q11EdgeS003G026082E0AtanP6) = N3.frac (88514081573177969534634111329152704903992341917128243136535392370804857590737227006124014017401127759442464644460865376766679708239073486328125) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (88514081573177969534634111329152704903992341917128243136535392370804857590737227006124014017401127759442464644460865376766679708239073486328125 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (88514081573177969534634111329152704903992341917128243136535392370804857590737227006124014017401127759442464644460865376766679708239073486328125 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G026082E0AtanDown) * q11EdgeS003G026082E0AtanP6) / (13 : Rat)) = N3.frac (88514081573177969534634111329152704903992341917128243136535392370804857590737227006124014017401127759442464644460865376766679708239073486328125) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt33 : ((-19644543157696440937651152679110604394798738533411190189708913678237038667092274349576669231968737968231494687136259834955375870220365 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (88514081573177969534634111329152704903992341917128243136535392370804857590737227006124014017401127759442464644460865376766679708239073486328125 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (-308734340692357445295869416546506797260597097905814246432230106541503057285652292301733319355073511527844443114249174191509940717185660621061470838602651430745 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G026082E0AtanDown * q11EdgeS003G026082E0AtanH0) - (((-q11EdgeS003G026082E0AtanDown) * q11EdgeS003G026082E0AtanP6) / (13 : Rat))) = N3.frac (-308734340692357445295869416546506797260597097905814246432230106541503057285652292301733319355073511527844443114249174191509940717185660621061470838602651430745) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt38 : ((-19644543157696440937651152679110604394798738533411190189708913678237038667092274349576669231968737968231494687136259834955375870220365 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (88514081573177969534634111329152704903992341917128243136535392370804857590737227006124014017401127759442464644460865376766679708239073486328125 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (-308734340692343814127307147139198463607452408389259031611574868792060030835227188353664345822114568429685763340574220051954693743917638552386402021285756899495 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G026082E0AtanDown * q11EdgeS003G026082E0AtanH0) + (((-q11EdgeS003G026082E0AtanDown) * q11EdgeS003G026082E0AtanP6) / (13 : Rat))) = N3.frac (-308734340692343814127307147139198463607452408389259031611574868792060030835227188353664345822114568429685763340574220051954693743917638552386402021285756899495) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-24766465811 : Int) * 1099511627776 - (-99065863245 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G026082E0AtanUp - q11EdgeS003G026082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt48 : ((-308734340692343814127307147139198463607452408389259031611574868792060030835227188353664345822114568429685763340574220051954693743917638552386402021285756899495 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 520 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (-308734340689218943828440838915585484780429448917204684870767232670050014718642191243105760436374142020519207877443233293902165714399295128731434447694160433319 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G026082E0AtanDown * q11EdgeS003G026082E0AtanH0) + (((-q11EdgeS003G026082E0AtanDown) * q11EdgeS003G026082E0AtanP6) / (13 : Rat))) + (q11EdgeS003G026082E0AtanUp - q11EdgeS003G026082E0AtanDown)) = N3.frac (-308734340689218943828440838915585484780429448917204684870767232670050014718642191243105760436374142020519207877443233293902165714399295128731434447694160433319) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G026082E0AtanSeries.lo = N3.frac (-308734340692357445295869416546506797260597097905814246432230106541503057285652292301733319355073511527844443114249174191509940717185660621061470838602651430745) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_674008d599944506
  have hBridge53 : q11EdgeS003G026082E0AtanSeries.hi = N3.frac (-308734340689218943828440838915585484780429448917204684870767232670050014718642191243105760436374142020519207877443233293902165714399295128731434447694160433319) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7d9e9d01699df2b6
  have hInt54 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt56 : (-308734340692357445295869416546506797260597097905814246432230106541503057285652292301733319355073511527844443114249174191509940717185660621061470838602651430745 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (-308734340692357445295869416546506797260597097905814246432230106541503057285652292301733319355073511527844443114249174191509940717185660621061470838602651430745 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G026082E0AtanDown * q11EdgeS003G026082E0AtanH0) - (((-q11EdgeS003G026082E0AtanDown) * q11EdgeS003G026082E0AtanP6) / (13 : Rat))) = q11EdgeS003G026082E0AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt60 : (-308734340689218943828440838915585484780429448917204684870767232670050014718642191243105760436374142020519207877443233293902165714399295128731434447694160433319 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (-308734340689218943828440838915585484780429448917204684870767232670050014718642191243105760436374142020519207877443233293902165714399295128731434447694160433319 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G026082E0AtanDown * q11EdgeS003G026082E0AtanH0) + (((-q11EdgeS003G026082E0AtanDown) * q11EdgeS003G026082E0AtanP6) / (13 : Rat))) + (q11EdgeS003G026082E0AtanUp - q11EdgeS003G026082E0AtanDown)) = q11EdgeS003G026082E0AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_dc0f96420cc460b4 : q11EdgeS003G026082E0AtanShifted.lo = N3.frac (254140377279263079976033757700418949453048860194776831367205943725278101707219846036065866770231421565211913096396827468038305681113976631083648526492422666297009168244896211) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G026082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cba649c3e89d23bb : q11EdgeS003G026082E0AtanShifted.hi = N3.frac (254140377280759634100055402335005308860886027786105469525980118704915481964737641113042780053236384112275701241990497791953810427784336162116780841601774471927877413522017837) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G026082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082E0AtanShifted_exact : atanS q11EdgeS003G026082E0AtanReduced = q11EdgeS003G026082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G026082E0AtanReduced q11EdgeS003G026082E0AtanRatio q11EdgeS003G026082E0AtanIndex q11EdgeS003G026082E0AtanSeries q11EdgeS003G026082E0AtanShifted
    q11EdgeS003G026082E0AtanIndex_exact q11EdgeS003G026082E0AtanRatio_exact q11EdgeS003G026082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G026082E0AtanSeries.lo = N3.frac (-308734340692357445295869416546506797260597097905814246432230106541503057285652292301733319355073511527844443114249174191509940717185660621061470838602651430745) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_674008d599944506
  have hBridge9 : q11EdgeS003G026082E0AtanSeries.hi = N3.frac (-308734340689218943828440838915585484780429448917204684870767232670050014718642191243105760436374142020519207877443233293902165714399295128731434447694160433319) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7d9e9d01699df2b6
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (-308734340692357445295869416546506797260597097905814246432230106541503057285652292301733319355073511527844443114249174191509940717185660621061470838602651430745 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (254140377279263079976033757700418949453048860194776831367205943725278101707219846036065866770231421565211913096396827468038305681113976631083648526492422666297009168244896211 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G026082E0AtanSeries.lo) = N3.frac (254140377279263079976033757700418949453048860194776831367205943725278101707219846036065866770231421565211913096396827468038305681113976631083648526492422666297009168244896211) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (-308734340689218943828440838915585484780429448917204684870767232670050014718642191243105760436374142020519207877443233293902165714399295128731434447694160433319 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (254140377280759634100055402335005308860886027786105469525980118704915481964737641113042780053236384112275701241990497791953810427784336162116780841601774471927877413522017837 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G026082E0AtanSeries.hi) = N3.frac (254140377280759634100055402335005308860886027786105469525980118704915481964737641113042780053236384112275701241990497791953810427784336162116780841601774471927877413522017837) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G026082E0AtanShifted.lo = N3.frac (254140377279263079976033757700418949453048860194776831367205943725278101707219846036065866770231421565211913096396827468038305681113976631083648526492422666297009168244896211) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dc0f96420cc460b4
  have hBridge21 : q11EdgeS003G026082E0AtanShifted.hi = N3.frac (254140377280759634100055402335005308860886027786105469525980118704915481964737641113042780053236384112275701241990497791953810427784336162116780841601774471927877413522017837) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cba649c3e89d23bb
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (254140377279263079976033757700418949453048860194776831367205943725278101707219846036065866770231421565211913096396827468038305681113976631083648526492422666297009168244896211 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (254140377279263079976033757700418949453048860194776831367205943725278101707219846036065866770231421565211913096396827468038305681113976631083648526492422666297009168244896211 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G026082E0AtanSeries.lo) = q11EdgeS003G026082E0AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (254140377280759634100055402335005308860886027786105469525980118704915481964737641113042780053236384112275701241990497791953810427784336162116780841601774471927877413522017837 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (254140377280759634100055402335005308860886027786105469525980118704915481964737641113042780053236384112275701241990497791953810427784336162116780841601774471927877413522017837 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G026082E0AtanSeries.hi) = q11EdgeS003G026082E0AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G026082E0AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_e5ed5066f02d9138 : q11EdgeS003G026082E0AtanPositive.lo = N3.frac (2319345509214851135896941111872261186353495395984108592461551250925375312944673653621246769691195543830688390535548734920293880178852563327561416044910997099570447001160872403) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G026082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8e66436c3f3b5ffe : q11EdgeS003G026082E0AtanPositive.hi = N3.frac (2319345509216347690029154416503107640791040570791748297498747572625235462837873385346884257799703204451347562087187980397479478852552141936295114544526427101317269886730407469) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G026082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082E0AtanPositive_exact : atanP q11EdgeS003G026082E0AtanMagnitude = q11EdgeS003G026082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G026082E0AtanMagnitude q11EdgeS003G026082E0AtanReduced q11EdgeS003G026082E0AtanShifted q11EdgeS003G026082E0AtanPositive
    q11EdgeS003G026082E0AtanReduced_exact q11EdgeS003G026082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G026082E0AtanMagnitude = N3.frac (750736794241190338009) (117398507387500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (117398507387500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 117398507387499999999 rfl
  have hInt7 : (1 : Int) * 117398507387500000000 < (750736794241190338009 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 633338286853690338008 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G026082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G026082E0AtanShifted.lo = N3.frac (254140377279263079976033757700418949453048860194776831367205943725278101707219846036065866770231421565211913096396827468038305681113976631083648526492422666297009168244896211) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dc0f96420cc460b4
  have hBridge24 : q11EdgeS003G026082E0AtanShifted.hi = N3.frac (254140377280759634100055402335005308860886027786105469525980118704915481964737641113042780053236384112275701241990497791953810427784336162116780841601774471927877413522017837) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cba649c3e89d23bb
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (254140377280759634100055402335005308860886027786105469525980118704915481964737641113042780053236384112275701241990497791953810427784336162116780841601774471927877413522017837 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2319345509214851135896941111872261186353495395984108592461551250925375312944673653621246769691195543830688390535548734920293880178852563327561416044910997099570447001160872403 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G026082E0AtanShifted.hi) = N3.frac (2319345509214851135896941111872261186353495395984108592461551250925375312944673653621246769691195543830688390535548734920293880178852563327561416044910997099570447001160872403) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (254140377279263079976033757700418949453048860194776831367205943725278101707219846036065866770231421565211913096396827468038305681113976631083648526492422666297009168244896211 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2319345509216347690029154416503107640791040570791748297498747572625235462837873385346884257799703204451347562087187980397479478852552141936295114544526427101317269886730407469 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G026082E0AtanShifted.lo) = N3.frac (2319345509216347690029154416503107640791040570791748297498747572625235462837873385346884257799703204451347562087187980397479478852552141936295114544526427101317269886730407469) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G026082E0AtanPositive.lo = N3.frac (2319345509214851135896941111872261186353495395984108592461551250925375312944673653621246769691195543830688390535548734920293880178852563327561416044910997099570447001160872403) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e5ed5066f02d9138
  have hBridge46 : q11EdgeS003G026082E0AtanPositive.hi = N3.frac (2319345509216347690029154416503107640791040570791748297498747572625235462837873385346884257799703204451347562087187980397479478852552141936295114544526427101317269886730407469) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8e66436c3f3b5ffe
  have hInt47 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (2319345509214851135896941111872261186353495395984108592461551250925375312944673653621246769691195543830688390535548734920293880178852563327561416044910997099570447001160872403 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2319345509214851135896941111872261186353495395984108592461551250925375312944673653621246769691195543830688390535548734920293880178852563327561416044910997099570447001160872403 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G026082E0AtanShifted.hi) = q11EdgeS003G026082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (2319345509216347690029154416503107640791040570791748297498747572625235462837873385346884257799703204451347562087187980397479478852552141936295114544526427101317269886730407469 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2319345509216347690029154416503107640791040570791748297498747572625235462837873385346884257799703204451347562087187980397479478852552141936295114544526427101317269886730407469 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G026082E0AtanShifted.lo) = q11EdgeS003G026082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G026082E0AtanValue_exact : atanI q11EdgeS003G026082E0AtanArgument = q11EdgeS003G026082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G026082E0AtanArgument q11EdgeS003G026082E0AtanMagnitude q11EdgeS003G026082E0AtanPositive q11EdgeS003G026082E0AtanValue
    q11EdgeS003G026082E0AtanMagnitude_exact q11EdgeS003G026082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G026082E0AtanArgument = N3.frac (750736794241190338009) (117398507387500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (117398507387500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 117398507387499999999 rfl
  have hInt7 : (0 : Int) * 117398507387500000000 ≤ (750736794241190338009 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 750736794241190338009 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G026082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G026082E0AtanPositive.lo = N3.frac (2319345509214851135896941111872261186353495395984108592461551250925375312944673653621246769691195543830688390535548734920293880178852563327561416044910997099570447001160872403) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e5ed5066f02d9138
  have hBridge10 : q11EdgeS003G026082E0AtanPositive.hi = N3.frac (2319345509216347690029154416503107640791040570791748297498747572625235462837873385346884257799703204451347562087187980397479478852552141936295114544526427101317269886730407469) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8e66436c3f3b5ffe
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1556551027127 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (2319345509214851135896941111872261186353495395984108592461551250925375312944673653621246769691195543830688390535548734920293880178852563327561416044910997099570447001160872403 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1015000716643065404821372480320178492399656191063202688376061954230836609266577024625852013590715826547593298485874643265402048423468172292062410444039556630328577462766665728 rfl
  have hInt13 : (2319345509214851135896941111872261186353495395984108592461551250925375312944673653621246769691195543830688390535548734920293880178852563327561416044910997099570447001160872403 : Int) * 1099511627776 < ((1556551027127 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 623331282608953601120228962942034883284773152981351238760325375501278355833962590093224667618399204106425486919969172274711188477747466931128517614443131369671422537233334271 rfl
  have hBridge14 : (rdn q11EdgeS003G026082E0AtanPositive.lo) = N3.frac (1556551027127) 1099511627776 := root129_rdn_cert (1556551027127 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1556551027129 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (2319345509216347690029154416503107640791040570791748297498747572625235462837873385346884257799703204451347562087187980397479478852552141936295114544526427101317269886730407469 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1022147387355796091185914936401478798997626612994883060732659345126111226908221391379876575568340962740072948824814296709779167616310780485841833612392622979257458715938258943 rfl
  have hInt17 : (2319345509216347690029154416503107640791040570791748297498747572625235462837873385346884257799703204451347562087187980397479478852552141936295114544526427101317269886730407469 : Int) * 1099511627776 ≤ (1556551027129 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 616184611896222914755686506860734576686802731049670866403727984606003738192318223339200105640774067913945836581029518830334069284904858737349094446090065020742541284061741056 rfl
  have hBridge18 : (rup q11EdgeS003G026082E0AtanPositive.hi) = N3.frac (1556551027129) 1099511627776 := root129_rup_cert (1556551027129 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G026082E0AtanValue.lo = N3.frac (1556551027127) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G026082E0AtanValue.hi = N3.frac (1556551027129) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1556551027127 : Int) * 1099511627776 = (1556551027127 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G026082E0AtanPositive.lo) = q11EdgeS003G026082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1556551027129 : Int) * 1099511627776 = (1556551027129 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G026082E0AtanPositive.hi) = q11EdgeS003G026082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G026082E0 : EV := ⟨⟨((214402355911 : Rat) / 1099511627776), ((214402356735 : Rat) / 1099511627776)⟩, ⟨((1895500438551 : Rat) / 2199023255552), ((947750219627 : Rat) / 1099511627776)⟩, ⟨((1556551027127 : Rat) / 1099511627776), ((1556551027129 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G026082E0AtU_exact : edge q11EdgeS003G026082E0U q11EdgeS003G026082Y = q11EdgeS003G026082E0 := by
  refine q11Edge082_exact q11EdgeS003G026082E0U q11EdgeS003G026082Y q11EdgeS003G026082E0LogArgument q11EdgeS003G026082E0AtanArgument q11EdgeS003G026082E0LogValue q11EdgeS003G026082E0AtanValue q11EdgeS003G026082E0
    q11EdgeS003G026082E0LogArgument_exact q11EdgeS003G026082E0AtanArgument_exact q11EdgeS003G026082E0LogValue_exact q11EdgeS003G026082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G026082E0U = N3.frac (750736794241190338009) (320910158181156205000) := rfl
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
  have hInt18 : (0 : Int) * 320910158181156205000 ≤ (750736794241190338009 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 750736794241190338009 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G026082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (64182031636231241 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64182031636231240 rfl
  have hInt22 : (0 : Int) * 64182031636231241 ≤ (23479701477500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23479701477500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G026082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G026082E0LogValue.lo = N3.frac (1895500438551) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G026082E0LogValue.hi = N3.frac (947750219627) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1895500438551 : Int) * (2199023255552 : Int) = (1895500438551 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082E0LogValue.lo) = N3.frac (1895500438551) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (947750219627 : Int) * (1099511627776 : Int) = (947750219627 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082E0LogValue.hi) = N3.frac (947750219627) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G026082E0AtanValue.lo = N3.frac (1556551027127) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G026082E0AtanValue.hi = N3.frac (1556551027129) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1895500438551 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-303522817001 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082E0LogValue.lo) - (1 : Rat)) = N3.frac (-303522817001) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (320910158181156205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (705688900783233404898545500160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (750736794241190338009 : Int) * (-303522817001 : Int) * (705688900783233404898545500160000 : Int) = (-227865746614386205619915041691009 : Int) * 320910158181156205000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G026082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082E0LogValue.lo) - (1 : Rat))) = N3.frac (-227865746614386205619915041691009) (705688900783233404898545500160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (64182031636231241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2205277814947604390307954688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (23479701477500000 : Int) * (1556551027127 : Int) * (2205277814947604390307954688 : Int) = (1142104795357436390004453125 : Int) * 64182031636231241 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G026082Y * q11EdgeS003G026082E0AtanValue.lo) = N3.frac (1142104795357436390004453125) (2205277814947604390307954688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (705688900783233404898545500160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2205277814947604390307954688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (705688900783233404898545500160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-227865746614386205619915041691009 : Int) * 2205277814947604390307954688 + (1142104795357436390004453125 : Int) * 705688900783233404898545500160000) * (705688900783233404898545500160000 : Int) = (137607787899993439181509958308991 : Int) * 705688900783233404898545500160000 * 2205277814947604390307954688 := rfl
  have hBridge57 : ((q11EdgeS003G026082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS003G026082Y * q11EdgeS003G026082E0AtanValue.lo)) = N3.frac (137607787899993439181509958308991) (705688900783233404898545500160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((947750219627 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-151761408149 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082E0LogValue.hi) - (1 : Rat)) = N3.frac (-151761408149) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (320910158181156205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (352844450391616702449272750080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (750736794241190338009 : Int) * (-151761408149 : Int) * (352844450391616702449272750080000 : Int) = (-113932873043309119634179117035341 : Int) * 320910158181156205000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G026082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082E0LogValue.hi) - (1 : Rat))) = N3.frac (-113932873043309119634179117035341) (352844450391616702449272750080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (64182031636231241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2205277814947604390307954688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (23479701477500000 : Int) * (1556551027129 : Int) * (2205277814947604390307954688 : Int) = (1142104795358903871346796875 : Int) * 64182031636231241 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G026082Y * q11EdgeS003G026082E0AtanValue.hi) = N3.frac (1142104795358903871346796875) (2205277814947604390307954688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (352844450391616702449272750080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2205277814947604390307954688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (352844450391616702449272750080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-113932873043309119634179117035341 : Int) * 2205277814947604390307954688 + (1142104795358903871346796875 : Int) * 352844450391616702449272750080000) * (352844450391616702449272750080000 : Int) = (68803894214115499781308382964659 : Int) * 352844450391616702449272750080000 * 2205277814947604390307954688 := rfl
  have hBridge77 : ((q11EdgeS003G026082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS003G026082Y * q11EdgeS003G026082E0AtanValue.hi)) = N3.frac (68803894214115499781308382964659) (352844450391616702449272750080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (705688900783233404898545500160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (214402355911 : Int) * 705688900783233404898545500160000 ≤ (137607787899993439181509958308991 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 407167875740148210340763340374016 rfl
  have hInt80 : (137607787899993439181509958308991 : Int) * 1099511627776 < ((214402355911 : Int)+1) * 705688900783233404898545500160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 298521025043085194557782159785983 rfl
  have hBridge81 : (rdn ((q11EdgeS003G026082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS003G026082Y * q11EdgeS003G026082E0AtanValue.lo))) = N3.frac (214402355911) 1099511627776 := root129_rdn_cert (214402355911 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (352844450391616702449272750080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((214402356735 : Int)-1) * 352844450391616702449272750080000 < (68803894214115499781308382964659 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 214271199096444470989218732048383 rfl
  have hInt84 : (68803894214115499781308382964659 : Int) * 1099511627776 ≤ (214402356735 : Int) * 352844450391616702449272750080000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 138573251295172231460054018031616 rfl
  have hBridge85 : (rup ((q11EdgeS003G026082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS003G026082Y * q11EdgeS003G026082E0AtanValue.hi))) = N3.frac (214402356735) 1099511627776 := root129_rup_cert (214402356735 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G026082E0.g.lo = N3.frac (214402355911) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (214402355911 : Int) * 1099511627776 = (214402355911 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G026082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS003G026082Y * q11EdgeS003G026082E0AtanValue.lo))) = q11EdgeS003G026082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G026082E0.g.hi = N3.frac (214402356735) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (214402356735 : Int) * 1099511627776 = (214402356735 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G026082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS003G026082Y * q11EdgeS003G026082E0AtanValue.hi))) = q11EdgeS003G026082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G026082E0.l.lo = N3.frac (1895500438551) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1895500438551 : Int) * 2199023255552 = (1895500438551 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082E0LogValue.lo) = q11EdgeS003G026082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G026082E0.l.hi = N3.frac (947750219627) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (947750219627 : Int) * 1099511627776 = (947750219627 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082E0LogValue.hi) = q11EdgeS003G026082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G026082E0.a.lo = N3.frac (1556551027127) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1556551027127 : Int) * 1099511627776 = (1556551027127 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G026082E0AtanValue.lo = q11EdgeS003G026082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G026082E0.a.hi = N3.frac (1556551027129) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1556551027129 : Int) * 1099511627776 = (1556551027129 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G026082E0AtanValue.hi = q11EdgeS003G026082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G026082E0_exact : edge (q11EdgeS003G026082X) q11EdgeS003G026082Y = q11EdgeS003G026082E0 := by
  rw [q11EdgeS003G026082E0U_exact]
  exact q11EdgeS003G026082E0AtU_exact

end Li2Lean.P0.Q11Data
end
