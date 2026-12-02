/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G006.Coordinates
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
def q11EdgeS001G006082E2U : Rat := ((2018313165741221079761 : Rat) / 5006365377294567445000)
def q11EdgeS001G006082E2LogArgument : Rat := ((4240491410356555444086191396212062723817121 : Rat) / 25063694290973776644765473509653828025000000)
def q11EdgeS001G006082E2AtanArgument : Rat := ((2018313165741221079761 : Rat) / 408538095350000000000)
theorem q11EdgeS001G006082E2U_exact : q11EdgeS001G006082X - 2 = q11EdgeS001G006082E2U := by
  have hBridge1 : q11EdgeS001G006082X = N3.frac (12031043920330355969761) (5006365377294567445000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (5006365377294567445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5006365377294567445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031043920330355969761 : Int) * 1 - (2 : Int) * 5006365377294567445000) * (5006365377294567445000 : Int) = (2018313165741221079761 : Int) * 5006365377294567445000 * 1 := rfl
  have hBridge7 : (q11EdgeS001G006082X - (2 : Rat)) = N3.frac (2018313165741221079761) (5006365377294567445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G006082E2U = N3.frac (2018313165741221079761) (5006365377294567445000) := rfl
  have hInt9 : (5006365377294567445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5006365377294567445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2018313165741221079761 : Int) * 5006365377294567445000 = (2018313165741221079761 : Int) * 5006365377294567445000 := rfl
  have hBridge12 : (q11EdgeS001G006082X - (2 : Rat)) = q11EdgeS001G006082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G006082E2LogArgument_exact : q11EdgeS001G006082E2U ^ 2 + q11EdgeS001G006082Y ^ 2 = q11EdgeS001G006082E2LogArgument := by
  have hBridge1 : q11EdgeS001G006082E2U = N3.frac (2018313165741221079761) (5006365377294567445000) := rfl
  have hInt2 : (5006365377294567445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5006365377294567445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25063694290973776644765473509653828025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2018313165741221079761 : Int) * (2018313165741221079761 : Int) * (25063694290973776644765473509653828025000000 : Int) = (4073588035004349752463691396212062723817121 : Int) * 5006365377294567445000 * 5006365377294567445000 := rfl
  have hBridge6 : (q11EdgeS001G006082E2U * q11EdgeS001G006082E2U) = N3.frac (4073588035004349752463691396212062723817121) (25063694290973776644765473509653828025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082E2U ^ 2) = (q11EdgeS001G006082E2U * q11EdgeS001G006082E2U) := pow_two q11EdgeS001G006082E2U
  have hBridge8 : (q11EdgeS001G006082E2U ^ 2) = N3.frac (4073588035004349752463691396212062723817121) (25063694290973776644765473509653828025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082Y = N3.frac (81707619070000000) (1001273075458913489) := rfl
  have hInt10 : (1001273075458913489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1001273075458913489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1002547771638951065790618940386153121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (81707619070000000 : Int) * (81707619070000000 : Int) * (1002547771638951065790618940386153121 : Int) = (6676135014088227664900000000000000 : Int) * 1001273075458913489 * 1001273075458913489 := rfl
  have hBridge14 : (q11EdgeS001G006082Y * q11EdgeS001G006082Y) = N3.frac (6676135014088227664900000000000000) (1002547771638951065790618940386153121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G006082Y ^ 2) = (q11EdgeS001G006082Y * q11EdgeS001G006082Y) := pow_two q11EdgeS001G006082Y
  have hBridge16 : (q11EdgeS001G006082Y ^ 2) = N3.frac (6676135014088227664900000000000000) (1002547771638951065790618940386153121) := hBridge15.trans hBridge14
  have hInt17 : (25063694290973776644765473509653828025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1002547771638951065790618940386153121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25063694290973776644765473509653828025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((4073588035004349752463691396212062723817121 : Int) * 1002547771638951065790618940386153121 + (6676135014088227664900000000000000 : Int) * 25063694290973776644765473509653828025000000) * (25063694290973776644765473509653828025000000 : Int) = (4240491410356555444086191396212062723817121 : Int) * 25063694290973776644765473509653828025000000 * 1002547771638951065790618940386153121 := rfl
  have hBridge21 : ((q11EdgeS001G006082E2U ^ 2) + (q11EdgeS001G006082Y ^ 2)) = N3.frac (4240491410356555444086191396212062723817121) (25063694290973776644765473509653828025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G006082E2LogArgument = N3.frac (4240491410356555444086191396212062723817121) (25063694290973776644765473509653828025000000) := rfl
  have hInt23 : (25063694290973776644765473509653828025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25063694290973776644765473509653828025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4240491410356555444086191396212062723817121 : Int) * 25063694290973776644765473509653828025000000 = (4240491410356555444086191396212062723817121 : Int) * 25063694290973776644765473509653828025000000 := rfl
  have hBridge26 : ((q11EdgeS001G006082E2U ^ 2) + (q11EdgeS001G006082Y ^ 2)) = q11EdgeS001G006082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G006082E2AtanArgument_exact : q11EdgeS001G006082E2U / q11EdgeS001G006082Y = q11EdgeS001G006082E2AtanArgument := by
  have hBridge1 : q11EdgeS001G006082E2U = N3.frac (2018313165741221079761) (5006365377294567445000) := rfl
  have hBridge2 : q11EdgeS001G006082Y = N3.frac (81707619070000000) (1001273075458913489) := rfl
  have hInt3 : (5006365377294567445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001273075458913489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (408538095350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (81707619070000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2018313165741221079761 : Int) * 1001273075458913489 * (408538095350000000000 : Int) = (2018313165741221079761 : Int) * 5006365377294567445000 * (81707619070000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G006082E2U / q11EdgeS001G006082Y) = N3.frac (2018313165741221079761) (408538095350000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G006082E2AtanArgument = N3.frac (2018313165741221079761) (408538095350000000000) := rfl
  have hInt10 : (408538095350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (408538095350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2018313165741221079761 : Int) * 408538095350000000000 = (2018313165741221079761 : Int) * 408538095350000000000 := rfl
  have hBridge13 : (q11EdgeS001G006082E2U / q11EdgeS001G006082Y) = q11EdgeS001G006082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G006082E2LogK : Int := -2
def q11EdgeS001G006082E2LogDown : Rat := ((93012417863 : Rat) / 137438953472)
def q11EdgeS001G006082E2LogUp : Rat := ((744099342905 : Rat) / 1099511627776)
def q11EdgeS001G006082E2LogY : Rat := ((-44426535609 : Rat) / 230451371335)
theorem q11EdgeS001G006082E2LogK_exact : logRed q11EdgeS001G006082E2LogArgument = q11EdgeS001G006082E2LogK := by
  have hBridge1 : q11EdgeS001G006082E2LogArgument = N3.frac (4240491410356555444086191396212062723817121) (25063694290973776644765473509653828025000000) := rfl
  have hInt2 : (25063694290973776644765473509653828025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (7740312323842616557718003367586164002309281 : Int) * 4240491410356555444086191396212062723817121 + (-1309572624916355575535258576415225447082525 : Int) * 25063694290973776644765473509653828025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G006082E2LogArgument.num = (4240491410356555444086191396212062723817121 : Int) ∧ q11EdgeS001G006082E2LogArgument.den = (25063694290973776644765473509653828025000000 : Nat) := N3.canonical hInt2 (7740312323842616557718003367586164002309281) (-1309572624916355575535258576415225447082525) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4240491410356555444086191396212062723817121 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4240491410356555444086191396212062723817121 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4240491410356555444086191396212062723817121 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25063694290973776644765473509653828025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25063694290973776644765473509653828025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25063694290973776644765473509653828025000000 = 144 := N3.log2 hInt8 hInt9
  have hInt11 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt12 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge13 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge13]
  have hBridge16 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge15
  have hBridge17 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge16.trans hBridge14
  have hInt18 : (25063694290973776644765473509653828025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3132961786371722080595684188706728503125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4240491410356555444086191396212062723817121 : Int) * 8 * (3132961786371722080595684188706728503125000 : Int) = (4240491410356555444086191396212062723817121 : Int) * 25063694290973776644765473509653828025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS001G006082E2LogArgument / pow2z (-3 : Int)) = N3.frac (4240491410356555444086191396212062723817121) (3132961786371722080595684188706728503125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : 0 < (3132961786371722080595684188706728503125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3132961786371722080595684188706728503124999 rfl
  have hInt42 : (4 : Int) * 3132961786371722080595684188706728503125000 < (4240491410356555444086191396212062723817121 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 189627085582778009875837433809274158951362 rfl
  have hBridge43 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G006082E2LogArgument / pow2z (-3 : Int)) := by simpa only [hBridge31, hBridge23] using N3.lt hInt40 hInt41 hInt42
  have hInt44 : (141 : Int) - 144 = -3 := rfl
  have he : (Nat.log2 q11EdgeS001G006082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G006082E2LogArgument.den : Int) = -3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4240491410356555444086191396212062723817121 : Int) - (Nat.log2 25063694290973776644765473509653828025000000 : Int)) = -3
    rw [hBridge7, hBridge10]
    exact hInt44
  exact root129_logRed_upper q11EdgeS001G006082E2LogArgument (-3) he hBridge43
theorem q11EdgeS001G006082E2LogDown_exact : rdn (q11EdgeS001G006082E2LogArgument / pow2z q11EdgeS001G006082E2LogK) = q11EdgeS001G006082E2LogDown := by
  have hInt1 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt2 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS001G006082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS001G006082E2LogK]
  have hBridge9 : pow2z q11EdgeS001G006082E2LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS001G006082E2LogArgument = N3.frac (4240491410356555444086191396212062723817121) (25063694290973776644765473509653828025000000) := rfl
  have hInt11 : (25063694290973776644765473509653828025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6265923572743444161191368377413457006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4240491410356555444086191396212062723817121 : Int) * 4 * (6265923572743444161191368377413457006250000 : Int) = (4240491410356555444086191396212062723817121 : Int) * 25063694290973776644765473509653828025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS001G006082E2LogArgument / pow2z q11EdgeS001G006082E2LogK) = N3.frac (4240491410356555444086191396212062723817121) (6265923572743444161191368377413457006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (6265923572743444161191368377413457006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (744099342904 : Int) * 6265923572743444161191368377413457006250000 ≤ (4240491410356555444086191396212062723817121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6201415963290187463453212473095013697952896 rfl
  have hInt19 : (4240491410356555444086191396212062723817121 : Int) * 1099511627776 < ((744099342904 : Int)+1) * 6265923572743444161191368377413457006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64507609453256697738155904318443308297103 rfl
  have hBridge20 : (rdn (q11EdgeS001G006082E2LogArgument / pow2z q11EdgeS001G006082E2LogK)) = N3.frac (744099342904) 1099511627776 := root129_rdn_cert (744099342904 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS001G006082E2LogDown = N3.frac (93012417863) (137438953472) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (744099342904 : Int) * 137438953472 = (93012417863 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS001G006082E2LogArgument / pow2z q11EdgeS001G006082E2LogK)) = q11EdgeS001G006082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS001G006082E2LogUp_exact : rup (q11EdgeS001G006082E2LogArgument / pow2z q11EdgeS001G006082E2LogK) = q11EdgeS001G006082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge8 : ((1 : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt10 : (-(-2 : Int)).toNat = 2 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 2 = 4 := rfl
  have hBridge12 : (2 : Rat) ^ 2 = 4 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-2 : Int) = ((1 : Rat) / (4 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS001G006082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS001G006082E2LogK]
  have hBridge16 : pow2z q11EdgeS001G006082E2LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS001G006082E2LogArgument = N3.frac (4240491410356555444086191396212062723817121) (25063694290973776644765473509653828025000000) := rfl
  have hInt18 : (25063694290973776644765473509653828025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6265923572743444161191368377413457006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4240491410356555444086191396212062723817121 : Int) * 4 * (6265923572743444161191368377413457006250000 : Int) = (4240491410356555444086191396212062723817121 : Int) * 25063694290973776644765473509653828025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS001G006082E2LogArgument / pow2z q11EdgeS001G006082E2LogK) = N3.frac (4240491410356555444086191396212062723817121) (6265923572743444161191368377413457006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (6265923572743444161191368377413457006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((744099342905 : Int)-1) * 6265923572743444161191368377413457006250000 < (4240491410356555444086191396212062723817121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6201415963290187463453212473095013697952895 rfl
  have hInt26 : (4240491410356555444086191396212062723817121 : Int) * 1099511627776 ≤ (744099342905 : Int) * 6265923572743444161191368377413457006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 64507609453256697738155904318443308297104 rfl
  have hBridge27 : (rup (q11EdgeS001G006082E2LogArgument / pow2z q11EdgeS001G006082E2LogK)) = N3.frac (744099342905) 1099511627776 := root129_rup_cert (744099342905 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS001G006082E2LogUp = N3.frac (744099342905) (1099511627776) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (744099342905 : Int) * 1099511627776 = (744099342905 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS001G006082E2LogArgument / pow2z q11EdgeS001G006082E2LogK)) = q11EdgeS001G006082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS001G006082E2LogY_exact : logCoordinate q11EdgeS001G006082E2LogDown = q11EdgeS001G006082E2LogY := by
  have hBridge1 : q11EdgeS001G006082E2LogDown = N3.frac (93012417863) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((93012417863 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-44426535609 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS001G006082E2LogDown - (1 : Rat)) = N3.frac (-44426535609) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((93012417863 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (230451371335 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS001G006082E2LogDown + (1 : Rat)) = N3.frac (230451371335) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (230451371335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (230451371335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-44426535609 : Int) * 137438953472 * (230451371335 : Int) = (-44426535609 : Int) * 137438953472 * (230451371335 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G006082E2LogDown - (1 : Rat)) / (q11EdgeS001G006082E2LogDown + (1 : Rat))) = N3.frac (-44426535609) (230451371335) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G006082E2LogDown = ((q11EdgeS001G006082E2LogDown - (1 : Rat)) / (q11EdgeS001G006082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G006082E2LogDown = N3.frac (-44426535609) (230451371335) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G006082E2LogY = N3.frac (-44426535609) (230451371335) := rfl
  have hInt23 : (230451371335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (230451371335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-44426535609 : Int) * 230451371335 = (-44426535609 : Int) * 230451371335 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G006082E2LogDown = q11EdgeS001G006082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G006082E2LogH0 : Rat := ((32942188793539507176642066261621192475478392557486006005759182977098712066191217970665495456306208066020024253952732 : Rat) / 32529972279048644312957304913840617832823814928856969839024739911704781961173912806349955541769106716720015361328125)
def q11EdgeS001G006082E2LogH1 : Rat := ((626558671776797907322876131616903852790294657414080187983970501102925566270287776924668141741 : Rat) / 1837580418477284414749707730694728102147963340557840047939994757736813271594030909976902734375)
def q11EdgeS001G006082E2LogH2 : Rat := ((2369786743647865003658825432491194657646799952769033111140517707673312 : Rat) / 11533643036797383287969012624367871223599249894969501217531850465828125)
def q11EdgeS001G006082E2LogH3 : Rat := ((31948923869431459640085288956670006186269011927 : Rat) / 217174040976932369596704507105605173834533198125)
def q11EdgeS001G006082E2LogH4 : Rat := ((601949633647962361512404 : Rat) / 5257675620468023908540275)
def q11EdgeS001G006082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G006082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G006082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G006082E2LogP1 : Rat := ((1973717066217745000881 : Rat) / 53107834550182059682225)
def q11EdgeS001G006082E2LogP2 : Rat := ((3895559057479182404597442355700666690776161 : Rat) / 2820442090609511293463694897475391867980950625)
def q11EdgeS001G006082E2LogP3 : Rat := ((7688731394205775762083680939725878019355042135618968531518797841 : Rat) / 149787571906459523220376787329452873033756492142461054773140915140625)
def q11EdgeS001G006082E2LogP4 : Rat := ((15175380370308095961598825792446082361251659193443206848847754622961526418156605897921 : Rat) / 7954893586481750713202197968375446329644862946137835705367942674185338838069397878687890625)
def q11EdgeS001G006082E2LogP5 : Rat := ((29951907223222851889475529573511575505588714597810393750677898559845379717137174714113546545424777941068401 : Rat) / 422467172455177198869575388491436595231478115959181426480840778074088077417843023459090331711287100217143056640625)
def q11EdgeS001G006082E2LogP6 : Rat := ((59116590452245492360156488656960679825540243941429813058416599204495964185224655234001391517412733557214598106328634341826261281 : Rat) / 22436316697632782207665540594637449315818090602967500607086051058428161329741388730618491729423548891960229295662866101983107363525390625)
theorem q11EdgeS001G006082E2LogH6_exact : hsum (q11EdgeS001G006082E2LogY ^ 2) 6 0 = q11EdgeS001G006082E2LogH6 := by
  have hBridge1 : q11EdgeS001G006082E2LogY = N3.frac (-44426535609) (230451371335) := rfl
  have hInt2 : (230451371335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (230451371335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (53107834550182059682225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-44426535609 : Int) * (-44426535609 : Int) * (53107834550182059682225 : Int) = (1973717066217745000881 : Int) * 230451371335 * 230451371335 := rfl
  have hBridge6 : (q11EdgeS001G006082E2LogY * q11EdgeS001G006082E2LogY) = N3.frac (1973717066217745000881) (53107834550182059682225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082E2LogY ^ 2) = (q11EdgeS001G006082E2LogY * q11EdgeS001G006082E2LogY) := pow_two q11EdgeS001G006082E2LogY
  have hBridge8 : (q11EdgeS001G006082E2LogY ^ 2) = N3.frac (1973717066217745000881) (53107834550182059682225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G006082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G006082E2LogH5_exact : hsum (q11EdgeS001G006082E2LogY ^ 2) 5 1 = q11EdgeS001G006082E2LogH5 := by
  have hBridge1 : q11EdgeS001G006082E2LogY = N3.frac (-44426535609) (230451371335) := rfl
  have hInt2 : (230451371335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (230451371335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (53107834550182059682225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-44426535609 : Int) * (-44426535609 : Int) * (53107834550182059682225 : Int) = (1973717066217745000881 : Int) * 230451371335 * 230451371335 := rfl
  have hBridge6 : (q11EdgeS001G006082E2LogY * q11EdgeS001G006082E2LogY) = N3.frac (1973717066217745000881) (53107834550182059682225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082E2LogY ^ 2) = (q11EdgeS001G006082E2LogY * q11EdgeS001G006082E2LogY) := pow_two q11EdgeS001G006082E2LogY
  have hBridge8 : (q11EdgeS001G006082E2LogY ^ 2) = N3.frac (1973717066217745000881) (53107834550182059682225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G006082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (53107834550182059682225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1973717066217745000881 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 53107834550182059682225 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G006082E2LogY ^ 2) * q11EdgeS001G006082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G006082E2LogY ^ 2) * q11EdgeS001G006082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G006082E2LogY ^ 2) * q11EdgeS001G006082E2LogH6)) = q11EdgeS001G006082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G006082E2LogY ^ 2) 5 0 q11EdgeS001G006082E2LogH6 q11EdgeS001G006082E2LogH5 q11EdgeS001G006082E2LogH6_exact hBridge32
theorem q11EdgeS001G006082E2LogH4_exact : hsum (q11EdgeS001G006082E2LogY ^ 2) 4 2 = q11EdgeS001G006082E2LogH4 := by
  have hBridge1 : q11EdgeS001G006082E2LogY = N3.frac (-44426535609) (230451371335) := rfl
  have hInt2 : (230451371335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (230451371335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (53107834550182059682225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-44426535609 : Int) * (-44426535609 : Int) * (53107834550182059682225 : Int) = (1973717066217745000881 : Int) * 230451371335 * 230451371335 := rfl
  have hBridge6 : (q11EdgeS001G006082E2LogY * q11EdgeS001G006082E2LogY) = N3.frac (1973717066217745000881) (53107834550182059682225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082E2LogY ^ 2) = (q11EdgeS001G006082E2LogY * q11EdgeS001G006082E2LogY) := pow_two q11EdgeS001G006082E2LogY
  have hBridge8 : (q11EdgeS001G006082E2LogY ^ 2) = N3.frac (1973717066217745000881) (53107834550182059682225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082E2LogH4 = N3.frac (601949633647962361512404) (5257675620468023908540275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G006082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (53107834550182059682225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (584186180052002656504475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1973717066217745000881 : Int) * (1 : Int) * (584186180052002656504475 : Int) = (1973717066217745000881 : Int) * 53107834550182059682225 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G006082E2LogY ^ 2) * q11EdgeS001G006082E2LogH5) = N3.frac (1973717066217745000881) (584186180052002656504475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (584186180052002656504475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5257675620468023908540275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 584186180052002656504475 + (1973717066217745000881 : Int) * 9) * (5257675620468023908540275 : Int) = (601949633647962361512404 : Int) * 9 * 584186180052002656504475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G006082E2LogY ^ 2) * q11EdgeS001G006082E2LogH5)) = N3.frac (601949633647962361512404) (5257675620468023908540275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5257675620468023908540275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5257675620468023908540275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (601949633647962361512404 : Int) * 5257675620468023908540275 = (601949633647962361512404 : Int) * 5257675620468023908540275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G006082E2LogY ^ 2) * q11EdgeS001G006082E2LogH5)) = q11EdgeS001G006082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G006082E2LogY ^ 2) 4 1 q11EdgeS001G006082E2LogH5 q11EdgeS001G006082E2LogH4 q11EdgeS001G006082E2LogH5_exact hBridge32
theorem q11EdgeS001G006082E2LogH3_exact : hsum (q11EdgeS001G006082E2LogY ^ 2) 3 3 = q11EdgeS001G006082E2LogH3 := by
  have hBridge1 : q11EdgeS001G006082E2LogY = N3.frac (-44426535609) (230451371335) := rfl
  have hInt2 : (230451371335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (230451371335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (53107834550182059682225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-44426535609 : Int) * (-44426535609 : Int) * (53107834550182059682225 : Int) = (1973717066217745000881 : Int) * 230451371335 * 230451371335 := rfl
  have hBridge6 : (q11EdgeS001G006082E2LogY * q11EdgeS001G006082E2LogY) = N3.frac (1973717066217745000881) (53107834550182059682225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082E2LogY ^ 2) = (q11EdgeS001G006082E2LogY * q11EdgeS001G006082E2LogY) := pow_two q11EdgeS001G006082E2LogY
  have hBridge8 : (q11EdgeS001G006082E2LogY ^ 2) = N3.frac (1973717066217745000881) (53107834550182059682225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082E2LogH3 = N3.frac (31948923869431459640085288956670006186269011927) (217174040976932369596704507105605173834533198125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G006082E2LogH4 = N3.frac (601949633647962361512404) (5257675620468023908540275) := rfl
  have hInt19 : (53107834550182059682225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5257675620468023908540275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (31024862996704624228100643872229310547790456875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1973717066217745000881 : Int) * (601949633647962361512404 : Int) * (31024862996704624228100643872229310547790456875 : Int) = (132008696103833630283520726348670805496936436 : Int) * 53107834550182059682225 * 5257675620468023908540275 := rfl
  have hBridge23 : ((q11EdgeS001G006082E2LogY ^ 2) * q11EdgeS001G006082E2LogH4) = N3.frac (132008696103833630283520726348670805496936436) (31024862996704624228100643872229310547790456875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (31024862996704624228100643872229310547790456875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (217174040976932369596704507105605173834533198125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 31024862996704624228100643872229310547790456875 + (132008696103833630283520726348670805496936436 : Int) * 7) * (217174040976932369596704507105605173834533198125 : Int) = (31948923869431459640085288956670006186269011927 : Int) * 7 * 31024862996704624228100643872229310547790456875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G006082E2LogY ^ 2) * q11EdgeS001G006082E2LogH4)) = N3.frac (31948923869431459640085288956670006186269011927) (217174040976932369596704507105605173834533198125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (217174040976932369596704507105605173834533198125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (217174040976932369596704507105605173834533198125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (31948923869431459640085288956670006186269011927 : Int) * 217174040976932369596704507105605173834533198125 = (31948923869431459640085288956670006186269011927 : Int) * 217174040976932369596704507105605173834533198125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G006082E2LogY ^ 2) * q11EdgeS001G006082E2LogH4)) = q11EdgeS001G006082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G006082E2LogY ^ 2) 3 2 q11EdgeS001G006082E2LogH4 q11EdgeS001G006082E2LogH3 q11EdgeS001G006082E2LogH4_exact hBridge32
theorem q11EdgeS001G006082E2LogH2_exact : hsum (q11EdgeS001G006082E2LogY ^ 2) 2 4 = q11EdgeS001G006082E2LogH2 := by
  have hBridge1 : q11EdgeS001G006082E2LogY = N3.frac (-44426535609) (230451371335) := rfl
  have hInt2 : (230451371335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (230451371335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (53107834550182059682225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-44426535609 : Int) * (-44426535609 : Int) * (53107834550182059682225 : Int) = (1973717066217745000881 : Int) * 230451371335 * 230451371335 := rfl
  have hBridge6 : (q11EdgeS001G006082E2LogY * q11EdgeS001G006082E2LogY) = N3.frac (1973717066217745000881) (53107834550182059682225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082E2LogY ^ 2) = (q11EdgeS001G006082E2LogY * q11EdgeS001G006082E2LogY) := pow_two q11EdgeS001G006082E2LogY
  have hBridge8 : (q11EdgeS001G006082E2LogY ^ 2) = N3.frac (1973717066217745000881) (53107834550182059682225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082E2LogH2 = N3.frac (2369786743647865003658825432491194657646799952769033111140517707673312) (11533643036797383287969012624367871223599249894969501217531850465828125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G006082E2LogH3 = N3.frac (31948923869431459640085288956670006186269011927) (217174040976932369596704507105605173834533198125) := rfl
  have hInt19 : (53107834550182059682225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (217174040976932369596704507105605173834533198125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11533643036797383287969012624367871223599249894969501217531850465828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1973717066217745000881 : Int) * (31948923869431459640085288956670006186269011927 : Int) * (11533643036797383287969012624367871223599249894969501217531850465828125 : Int) = (63058136288388346065022907617620412926949973775132867634147614507687 : Int) * 53107834550182059682225 * 217174040976932369596704507105605173834533198125 := rfl
  have hBridge23 : ((q11EdgeS001G006082E2LogY ^ 2) * q11EdgeS001G006082E2LogH3) = N3.frac (63058136288388346065022907617620412926949973775132867634147614507687) (11533643036797383287969012624367871223599249894969501217531850465828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11533643036797383287969012624367871223599249894969501217531850465828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11533643036797383287969012624367871223599249894969501217531850465828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11533643036797383287969012624367871223599249894969501217531850465828125 + (63058136288388346065022907617620412926949973775132867634147614507687 : Int) * 5) * (11533643036797383287969012624367871223599249894969501217531850465828125 : Int) = (2369786743647865003658825432491194657646799952769033111140517707673312 : Int) * 5 * 11533643036797383287969012624367871223599249894969501217531850465828125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G006082E2LogY ^ 2) * q11EdgeS001G006082E2LogH3)) = N3.frac (2369786743647865003658825432491194657646799952769033111140517707673312) (11533643036797383287969012624367871223599249894969501217531850465828125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11533643036797383287969012624367871223599249894969501217531850465828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11533643036797383287969012624367871223599249894969501217531850465828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2369786743647865003658825432491194657646799952769033111140517707673312 : Int) * 11533643036797383287969012624367871223599249894969501217531850465828125 = (2369786743647865003658825432491194657646799952769033111140517707673312 : Int) * 11533643036797383287969012624367871223599249894969501217531850465828125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G006082E2LogY ^ 2) * q11EdgeS001G006082E2LogH3)) = q11EdgeS001G006082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G006082E2LogY ^ 2) 2 3 q11EdgeS001G006082E2LogH3 q11EdgeS001G006082E2LogH2 q11EdgeS001G006082E2LogH3_exact hBridge32
theorem q11EdgeS001G006082E2LogH1_exact : hsum (q11EdgeS001G006082E2LogY ^ 2) 1 5 = q11EdgeS001G006082E2LogH1 := by
  have hBridge1 : q11EdgeS001G006082E2LogY = N3.frac (-44426535609) (230451371335) := rfl
  have hInt2 : (230451371335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (230451371335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (53107834550182059682225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-44426535609 : Int) * (-44426535609 : Int) * (53107834550182059682225 : Int) = (1973717066217745000881 : Int) * 230451371335 * 230451371335 := rfl
  have hBridge6 : (q11EdgeS001G006082E2LogY * q11EdgeS001G006082E2LogY) = N3.frac (1973717066217745000881) (53107834550182059682225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082E2LogY ^ 2) = (q11EdgeS001G006082E2LogY * q11EdgeS001G006082E2LogY) := pow_two q11EdgeS001G006082E2LogY
  have hBridge8 : (q11EdgeS001G006082E2LogY ^ 2) = N3.frac (1973717066217745000881) (53107834550182059682225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082E2LogH1 = N3.frac (626558671776797907322876131616903852790294657414080187983970501102925566270287776924668141741) (1837580418477284414749707730694728102147963340557840047939994757736813271594030909976902734375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G006082E2LogH2 = N3.frac (2369786743647865003658825432491194657646799952769033111140517707673312) (11533643036797383287969012624367871223599249894969501217531850465828125) := rfl
  have hInt19 : (53107834550182059682225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11533643036797383287969012624367871223599249894969501217531850465828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (612526806159094804916569243564909367382654446852613349313331585912271090531343636658967578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1973717066217745000881 : Int) * (2369786743647865003658825432491194657646799952769033111140517707673312 : Int) * (612526806159094804916569243564909367382654446852613349313331585912271090531343636658967578125 : Int) = (4677288539234367468768962683998161802546736853822279556879638396884825246314713421900187872 : Int) * 53107834550182059682225 * 11533643036797383287969012624367871223599249894969501217531850465828125 := rfl
  have hBridge23 : ((q11EdgeS001G006082E2LogY ^ 2) * q11EdgeS001G006082E2LogH2) = N3.frac (4677288539234367468768962683998161802546736853822279556879638396884825246314713421900187872) (612526806159094804916569243564909367382654446852613349313331585912271090531343636658967578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (612526806159094804916569243564909367382654446852613349313331585912271090531343636658967578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1837580418477284414749707730694728102147963340557840047939994757736813271594030909976902734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 612526806159094804916569243564909367382654446852613349313331585912271090531343636658967578125 + (4677288539234367468768962683998161802546736853822279556879638396884825246314713421900187872 : Int) * 3) * (1837580418477284414749707730694728102147963340557840047939994757736813271594030909976902734375 : Int) = (626558671776797907322876131616903852790294657414080187983970501102925566270287776924668141741 : Int) * 3 * 612526806159094804916569243564909367382654446852613349313331585912271090531343636658967578125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G006082E2LogY ^ 2) * q11EdgeS001G006082E2LogH2)) = N3.frac (626558671776797907322876131616903852790294657414080187983970501102925566270287776924668141741) (1837580418477284414749707730694728102147963340557840047939994757736813271594030909976902734375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1837580418477284414749707730694728102147963340557840047939994757736813271594030909976902734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1837580418477284414749707730694728102147963340557840047939994757736813271594030909976902734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (626558671776797907322876131616903852790294657414080187983970501102925566270287776924668141741 : Int) * 1837580418477284414749707730694728102147963340557840047939994757736813271594030909976902734375 = (626558671776797907322876131616903852790294657414080187983970501102925566270287776924668141741 : Int) * 1837580418477284414749707730694728102147963340557840047939994757736813271594030909976902734375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G006082E2LogY ^ 2) * q11EdgeS001G006082E2LogH2)) = q11EdgeS001G006082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G006082E2LogY ^ 2) 1 4 q11EdgeS001G006082E2LogH2 q11EdgeS001G006082E2LogH1 q11EdgeS001G006082E2LogH2_exact hBridge32
theorem q11EdgeS001G006082E2LogH0_exact : hsum (q11EdgeS001G006082E2LogY ^ 2) 0 6 = q11EdgeS001G006082E2LogH0 := by
  have hBridge1 : q11EdgeS001G006082E2LogY = N3.frac (-44426535609) (230451371335) := rfl
  have hInt2 : (230451371335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (230451371335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (53107834550182059682225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-44426535609 : Int) * (-44426535609 : Int) * (53107834550182059682225 : Int) = (1973717066217745000881 : Int) * 230451371335 * 230451371335 := rfl
  have hBridge6 : (q11EdgeS001G006082E2LogY * q11EdgeS001G006082E2LogY) = N3.frac (1973717066217745000881) (53107834550182059682225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082E2LogY ^ 2) = (q11EdgeS001G006082E2LogY * q11EdgeS001G006082E2LogY) := pow_two q11EdgeS001G006082E2LogY
  have hBridge8 : (q11EdgeS001G006082E2LogY ^ 2) = N3.frac (1973717066217745000881) (53107834550182059682225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082E2LogH0 = N3.frac (32942188793539507176642066261621192475478392557486006005759182977098712066191217970665495456306208066020024253952732) (32529972279048644312957304913840617832823814928856969839024739911704781961173912806349955541769106716720015361328125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G006082E2LogH1 = N3.frac (626558671776797907322876131616903852790294657414080187983970501102925566270287776924668141741) (1837580418477284414749707730694728102147963340557840047939994757736813271594030909976902734375) := rfl
  have hInt19 : (53107834550182059682225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1837580418477284414749707730694728102147963340557840047939994757736813271594030909976902734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (32529972279048644312957304913840617832823814928856969839024739911704781961173912806349955541769106716720015361328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1973717066217745000881 : Int) * (626558671776797907322876131616903852790294657414080187983970501102925566270287776924668141741 : Int) * (32529972279048644312957304913840617832823814928856969839024739911704781961173912806349955541769106716720015361328125 : Int) = (412216514490862863684761347780574642654577628629036166734443065393930105017305164315539914537101349300008892624607 : Int) * 53107834550182059682225 * 1837580418477284414749707730694728102147963340557840047939994757736813271594030909976902734375 := rfl
  have hBridge23 : ((q11EdgeS001G006082E2LogY ^ 2) * q11EdgeS001G006082E2LogH1) = N3.frac (412216514490862863684761347780574642654577628629036166734443065393930105017305164315539914537101349300008892624607) (32529972279048644312957304913840617832823814928856969839024739911704781961173912806349955541769106716720015361328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (32529972279048644312957304913840617832823814928856969839024739911704781961173912806349955541769106716720015361328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (32529972279048644312957304913840617832823814928856969839024739911704781961173912806349955541769106716720015361328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 32529972279048644312957304913840617832823814928856969839024739911704781961173912806349955541769106716720015361328125 + (412216514490862863684761347780574642654577628629036166734443065393930105017305164315539914537101349300008892624607 : Int) * 1) * (32529972279048644312957304913840617832823814928856969839024739911704781961173912806349955541769106716720015361328125 : Int) = (32942188793539507176642066261621192475478392557486006005759182977098712066191217970665495456306208066020024253952732 : Int) * 1 * 32529972279048644312957304913840617832823814928856969839024739911704781961173912806349955541769106716720015361328125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G006082E2LogY ^ 2) * q11EdgeS001G006082E2LogH1)) = N3.frac (32942188793539507176642066261621192475478392557486006005759182977098712066191217970665495456306208066020024253952732) (32529972279048644312957304913840617832823814928856969839024739911704781961173912806349955541769106716720015361328125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (32529972279048644312957304913840617832823814928856969839024739911704781961173912806349955541769106716720015361328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (32529972279048644312957304913840617832823814928856969839024739911704781961173912806349955541769106716720015361328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (32942188793539507176642066261621192475478392557486006005759182977098712066191217970665495456306208066020024253952732 : Int) * 32529972279048644312957304913840617832823814928856969839024739911704781961173912806349955541769106716720015361328125 = (32942188793539507176642066261621192475478392557486006005759182977098712066191217970665495456306208066020024253952732 : Int) * 32529972279048644312957304913840617832823814928856969839024739911704781961173912806349955541769106716720015361328125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G006082E2LogY ^ 2) * q11EdgeS001G006082E2LogH1)) = q11EdgeS001G006082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G006082E2LogY ^ 2) 0 5 q11EdgeS001G006082E2LogH1 q11EdgeS001G006082E2LogH0 q11EdgeS001G006082E2LogH1_exact hBridge32
theorem q11EdgeS001G006082E2LogP0_exact : (q11EdgeS001G006082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G006082E2LogP0 := by
  have hBridge1 : q11EdgeS001G006082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G006082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G006082E2LogP1_exact : (q11EdgeS001G006082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G006082E2LogP1 := by
  have hBridge1 : q11EdgeS001G006082E2LogP1 = N3.frac (1973717066217745000881) (53107834550182059682225) := rfl
  have hBridge2 : q11EdgeS001G006082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G006082E2LogY = N3.frac (-44426535609) (230451371335) := rfl
  have hInt4 : (230451371335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (230451371335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (53107834550182059682225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-44426535609 : Int) * (-44426535609 : Int) * (53107834550182059682225 : Int) = (1973717066217745000881 : Int) * 230451371335 * 230451371335 := rfl
  have hBridge8 : (q11EdgeS001G006082E2LogY * q11EdgeS001G006082E2LogY) = N3.frac (1973717066217745000881) (53107834550182059682225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082E2LogY ^ 2) = (q11EdgeS001G006082E2LogY * q11EdgeS001G006082E2LogY) := pow_two q11EdgeS001G006082E2LogY
  have hBridge10 : (q11EdgeS001G006082E2LogY ^ 2) = N3.frac (1973717066217745000881) (53107834550182059682225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (53107834550182059682225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (53107834550182059682225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1973717066217745000881 : Int) * (53107834550182059682225 : Int) = (1973717066217745000881 : Int) * 1 * 53107834550182059682225 := rfl
  have hBridge15 : (q11EdgeS001G006082E2LogP0 * (q11EdgeS001G006082E2LogY ^ 2)) = N3.frac (1973717066217745000881) (53107834550182059682225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (53107834550182059682225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (53107834550182059682225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1973717066217745000881 : Int) * 53107834550182059682225 = (1973717066217745000881 : Int) * 53107834550182059682225 := rfl
  have hBridge19 : (q11EdgeS001G006082E2LogP0 * (q11EdgeS001G006082E2LogY ^ 2)) = q11EdgeS001G006082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082E2LogY ^ 2) 0 q11EdgeS001G006082E2LogP0 q11EdgeS001G006082E2LogP1 q11EdgeS001G006082E2LogP0_exact hBridge19
theorem q11EdgeS001G006082E2LogP2_exact : (q11EdgeS001G006082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G006082E2LogP2 := by
  have hBridge1 : q11EdgeS001G006082E2LogP2 = N3.frac (3895559057479182404597442355700666690776161) (2820442090609511293463694897475391867980950625) := rfl
  have hBridge2 : q11EdgeS001G006082E2LogP1 = N3.frac (1973717066217745000881) (53107834550182059682225) := rfl
  have hBridge3 : q11EdgeS001G006082E2LogY = N3.frac (-44426535609) (230451371335) := rfl
  have hInt4 : (230451371335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (230451371335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (53107834550182059682225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-44426535609 : Int) * (-44426535609 : Int) * (53107834550182059682225 : Int) = (1973717066217745000881 : Int) * 230451371335 * 230451371335 := rfl
  have hBridge8 : (q11EdgeS001G006082E2LogY * q11EdgeS001G006082E2LogY) = N3.frac (1973717066217745000881) (53107834550182059682225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082E2LogY ^ 2) = (q11EdgeS001G006082E2LogY * q11EdgeS001G006082E2LogY) := pow_two q11EdgeS001G006082E2LogY
  have hBridge10 : (q11EdgeS001G006082E2LogY ^ 2) = N3.frac (1973717066217745000881) (53107834550182059682225) := hBridge9.trans hBridge8
  have hInt11 : (53107834550182059682225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (53107834550182059682225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2820442090609511293463694897475391867980950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1973717066217745000881 : Int) * (1973717066217745000881 : Int) * (2820442090609511293463694897475391867980950625 : Int) = (3895559057479182404597442355700666690776161 : Int) * 53107834550182059682225 * 53107834550182059682225 := rfl
  have hBridge15 : (q11EdgeS001G006082E2LogP1 * (q11EdgeS001G006082E2LogY ^ 2)) = N3.frac (3895559057479182404597442355700666690776161) (2820442090609511293463694897475391867980950625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2820442090609511293463694897475391867980950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2820442090609511293463694897475391867980950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3895559057479182404597442355700666690776161 : Int) * 2820442090609511293463694897475391867980950625 = (3895559057479182404597442355700666690776161 : Int) * 2820442090609511293463694897475391867980950625 := rfl
  have hBridge19 : (q11EdgeS001G006082E2LogP1 * (q11EdgeS001G006082E2LogY ^ 2)) = q11EdgeS001G006082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082E2LogY ^ 2) 1 q11EdgeS001G006082E2LogP1 q11EdgeS001G006082E2LogP2 q11EdgeS001G006082E2LogP1_exact hBridge19
theorem q11EdgeS001G006082E2LogP3_exact : (q11EdgeS001G006082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G006082E2LogP3 := by
  have hBridge1 : q11EdgeS001G006082E2LogP3 = N3.frac (7688731394205775762083680939725878019355042135618968531518797841) (149787571906459523220376787329452873033756492142461054773140915140625) := rfl
  have hBridge2 : q11EdgeS001G006082E2LogP2 = N3.frac (3895559057479182404597442355700666690776161) (2820442090609511293463694897475391867980950625) := rfl
  have hBridge3 : q11EdgeS001G006082E2LogY = N3.frac (-44426535609) (230451371335) := rfl
  have hInt4 : (230451371335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (230451371335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (53107834550182059682225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-44426535609 : Int) * (-44426535609 : Int) * (53107834550182059682225 : Int) = (1973717066217745000881 : Int) * 230451371335 * 230451371335 := rfl
  have hBridge8 : (q11EdgeS001G006082E2LogY * q11EdgeS001G006082E2LogY) = N3.frac (1973717066217745000881) (53107834550182059682225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082E2LogY ^ 2) = (q11EdgeS001G006082E2LogY * q11EdgeS001G006082E2LogY) := pow_two q11EdgeS001G006082E2LogY
  have hBridge10 : (q11EdgeS001G006082E2LogY ^ 2) = N3.frac (1973717066217745000881) (53107834550182059682225) := hBridge9.trans hBridge8
  have hInt11 : (2820442090609511293463694897475391867980950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (53107834550182059682225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (149787571906459523220376787329452873033756492142461054773140915140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3895559057479182404597442355700666690776161 : Int) * (1973717066217745000881 : Int) * (149787571906459523220376787329452873033756492142461054773140915140625 : Int) = (7688731394205775762083680939725878019355042135618968531518797841 : Int) * 2820442090609511293463694897475391867980950625 * 53107834550182059682225 := rfl
  have hBridge15 : (q11EdgeS001G006082E2LogP2 * (q11EdgeS001G006082E2LogY ^ 2)) = N3.frac (7688731394205775762083680939725878019355042135618968531518797841) (149787571906459523220376787329452873033756492142461054773140915140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (149787571906459523220376787329452873033756492142461054773140915140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (149787571906459523220376787329452873033756492142461054773140915140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7688731394205775762083680939725878019355042135618968531518797841 : Int) * 149787571906459523220376787329452873033756492142461054773140915140625 = (7688731394205775762083680939725878019355042135618968531518797841 : Int) * 149787571906459523220376787329452873033756492142461054773140915140625 := rfl
  have hBridge19 : (q11EdgeS001G006082E2LogP2 * (q11EdgeS001G006082E2LogY ^ 2)) = q11EdgeS001G006082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082E2LogY ^ 2) 2 q11EdgeS001G006082E2LogP2 q11EdgeS001G006082E2LogP3 q11EdgeS001G006082E2LogP2_exact hBridge19
theorem q11EdgeS001G006082E2LogP4_exact : (q11EdgeS001G006082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G006082E2LogP4 := by
  have hBridge1 : q11EdgeS001G006082E2LogP4 = N3.frac (15175380370308095961598825792446082361251659193443206848847754622961526418156605897921) (7954893586481750713202197968375446329644862946137835705367942674185338838069397878687890625) := rfl
  have hBridge2 : q11EdgeS001G006082E2LogP3 = N3.frac (7688731394205775762083680939725878019355042135618968531518797841) (149787571906459523220376787329452873033756492142461054773140915140625) := rfl
  have hBridge3 : q11EdgeS001G006082E2LogY = N3.frac (-44426535609) (230451371335) := rfl
  have hInt4 : (230451371335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (230451371335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (53107834550182059682225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-44426535609 : Int) * (-44426535609 : Int) * (53107834550182059682225 : Int) = (1973717066217745000881 : Int) * 230451371335 * 230451371335 := rfl
  have hBridge8 : (q11EdgeS001G006082E2LogY * q11EdgeS001G006082E2LogY) = N3.frac (1973717066217745000881) (53107834550182059682225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082E2LogY ^ 2) = (q11EdgeS001G006082E2LogY * q11EdgeS001G006082E2LogY) := pow_two q11EdgeS001G006082E2LogY
  have hBridge10 : (q11EdgeS001G006082E2LogY ^ 2) = N3.frac (1973717066217745000881) (53107834550182059682225) := hBridge9.trans hBridge8
  have hInt11 : (149787571906459523220376787329452873033756492142461054773140915140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (53107834550182059682225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7954893586481750713202197968375446329644862946137835705367942674185338838069397878687890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7688731394205775762083680939725878019355042135618968531518797841 : Int) * (1973717066217745000881 : Int) * (7954893586481750713202197968375446329644862946137835705367942674185338838069397878687890625 : Int) = (15175380370308095961598825792446082361251659193443206848847754622961526418156605897921 : Int) * 149787571906459523220376787329452873033756492142461054773140915140625 * 53107834550182059682225 := rfl
  have hBridge15 : (q11EdgeS001G006082E2LogP3 * (q11EdgeS001G006082E2LogY ^ 2)) = N3.frac (15175380370308095961598825792446082361251659193443206848847754622961526418156605897921) (7954893586481750713202197968375446329644862946137835705367942674185338838069397878687890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7954893586481750713202197968375446329644862946137835705367942674185338838069397878687890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7954893586481750713202197968375446329644862946137835705367942674185338838069397878687890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15175380370308095961598825792446082361251659193443206848847754622961526418156605897921 : Int) * 7954893586481750713202197968375446329644862946137835705367942674185338838069397878687890625 = (15175380370308095961598825792446082361251659193443206848847754622961526418156605897921 : Int) * 7954893586481750713202197968375446329644862946137835705367942674185338838069397878687890625 := rfl
  have hBridge19 : (q11EdgeS001G006082E2LogP3 * (q11EdgeS001G006082E2LogY ^ 2)) = q11EdgeS001G006082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082E2LogY ^ 2) 3 q11EdgeS001G006082E2LogP3 q11EdgeS001G006082E2LogP4 q11EdgeS001G006082E2LogP3_exact hBridge19
theorem q11EdgeS001G006082E2LogP5_exact : (q11EdgeS001G006082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G006082E2LogP5 := by
  have hBridge1 : q11EdgeS001G006082E2LogP5 = N3.frac (29951907223222851889475529573511575505588714597810393750677898559845379717137174714113546545424777941068401) (422467172455177198869575388491436595231478115959181426480840778074088077417843023459090331711287100217143056640625) := rfl
  have hBridge2 : q11EdgeS001G006082E2LogP4 = N3.frac (15175380370308095961598825792446082361251659193443206848847754622961526418156605897921) (7954893586481750713202197968375446329644862946137835705367942674185338838069397878687890625) := rfl
  have hBridge3 : q11EdgeS001G006082E2LogY = N3.frac (-44426535609) (230451371335) := rfl
  have hInt4 : (230451371335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (230451371335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (53107834550182059682225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-44426535609 : Int) * (-44426535609 : Int) * (53107834550182059682225 : Int) = (1973717066217745000881 : Int) * 230451371335 * 230451371335 := rfl
  have hBridge8 : (q11EdgeS001G006082E2LogY * q11EdgeS001G006082E2LogY) = N3.frac (1973717066217745000881) (53107834550182059682225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082E2LogY ^ 2) = (q11EdgeS001G006082E2LogY * q11EdgeS001G006082E2LogY) := pow_two q11EdgeS001G006082E2LogY
  have hBridge10 : (q11EdgeS001G006082E2LogY ^ 2) = N3.frac (1973717066217745000881) (53107834550182059682225) := hBridge9.trans hBridge8
  have hInt11 : (7954893586481750713202197968375446329644862946137835705367942674185338838069397878687890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (53107834550182059682225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (422467172455177198869575388491436595231478115959181426480840778074088077417843023459090331711287100217143056640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15175380370308095961598825792446082361251659193443206848847754622961526418156605897921 : Int) * (1973717066217745000881 : Int) * (422467172455177198869575388491436595231478115959181426480840778074088077417843023459090331711287100217143056640625 : Int) = (29951907223222851889475529573511575505588714597810393750677898559845379717137174714113546545424777941068401 : Int) * 7954893586481750713202197968375446329644862946137835705367942674185338838069397878687890625 * 53107834550182059682225 := rfl
  have hBridge15 : (q11EdgeS001G006082E2LogP4 * (q11EdgeS001G006082E2LogY ^ 2)) = N3.frac (29951907223222851889475529573511575505588714597810393750677898559845379717137174714113546545424777941068401) (422467172455177198869575388491436595231478115959181426480840778074088077417843023459090331711287100217143056640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (422467172455177198869575388491436595231478115959181426480840778074088077417843023459090331711287100217143056640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (422467172455177198869575388491436595231478115959181426480840778074088077417843023459090331711287100217143056640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29951907223222851889475529573511575505588714597810393750677898559845379717137174714113546545424777941068401 : Int) * 422467172455177198869575388491436595231478115959181426480840778074088077417843023459090331711287100217143056640625 = (29951907223222851889475529573511575505588714597810393750677898559845379717137174714113546545424777941068401 : Int) * 422467172455177198869575388491436595231478115959181426480840778074088077417843023459090331711287100217143056640625 := rfl
  have hBridge19 : (q11EdgeS001G006082E2LogP4 * (q11EdgeS001G006082E2LogY ^ 2)) = q11EdgeS001G006082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082E2LogY ^ 2) 4 q11EdgeS001G006082E2LogP4 q11EdgeS001G006082E2LogP5 q11EdgeS001G006082E2LogP4_exact hBridge19
theorem q11EdgeS001G006082E2LogP6_exact : (q11EdgeS001G006082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G006082E2LogP6 := by
  have hBridge1 : q11EdgeS001G006082E2LogP6 = N3.frac (59116590452245492360156488656960679825540243941429813058416599204495964185224655234001391517412733557214598106328634341826261281) (22436316697632782207665540594637449315818090602967500607086051058428161329741388730618491729423548891960229295662866101983107363525390625) := rfl
  have hBridge2 : q11EdgeS001G006082E2LogP5 = N3.frac (29951907223222851889475529573511575505588714597810393750677898559845379717137174714113546545424777941068401) (422467172455177198869575388491436595231478115959181426480840778074088077417843023459090331711287100217143056640625) := rfl
  have hBridge3 : q11EdgeS001G006082E2LogY = N3.frac (-44426535609) (230451371335) := rfl
  have hInt4 : (230451371335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (230451371335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (53107834550182059682225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-44426535609 : Int) * (-44426535609 : Int) * (53107834550182059682225 : Int) = (1973717066217745000881 : Int) * 230451371335 * 230451371335 := rfl
  have hBridge8 : (q11EdgeS001G006082E2LogY * q11EdgeS001G006082E2LogY) = N3.frac (1973717066217745000881) (53107834550182059682225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082E2LogY ^ 2) = (q11EdgeS001G006082E2LogY * q11EdgeS001G006082E2LogY) := pow_two q11EdgeS001G006082E2LogY
  have hBridge10 : (q11EdgeS001G006082E2LogY ^ 2) = N3.frac (1973717066217745000881) (53107834550182059682225) := hBridge9.trans hBridge8
  have hInt11 : (422467172455177198869575388491436595231478115959181426480840778074088077417843023459090331711287100217143056640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (53107834550182059682225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (22436316697632782207665540594637449315818090602967500607086051058428161329741388730618491729423548891960229295662866101983107363525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29951907223222851889475529573511575505588714597810393750677898559845379717137174714113546545424777941068401 : Int) * (1973717066217745000881 : Int) * (22436316697632782207665540594637449315818090602967500607086051058428161329741388730618491729423548891960229295662866101983107363525390625 : Int) = (59116590452245492360156488656960679825540243941429813058416599204495964185224655234001391517412733557214598106328634341826261281 : Int) * 422467172455177198869575388491436595231478115959181426480840778074088077417843023459090331711287100217143056640625 * 53107834550182059682225 := rfl
  have hBridge15 : (q11EdgeS001G006082E2LogP5 * (q11EdgeS001G006082E2LogY ^ 2)) = N3.frac (59116590452245492360156488656960679825540243941429813058416599204495964185224655234001391517412733557214598106328634341826261281) (22436316697632782207665540594637449315818090602967500607086051058428161329741388730618491729423548891960229295662866101983107363525390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22436316697632782207665540594637449315818090602967500607086051058428161329741388730618491729423548891960229295662866101983107363525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (22436316697632782207665540594637449315818090602967500607086051058428161329741388730618491729423548891960229295662866101983107363525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (59116590452245492360156488656960679825540243941429813058416599204495964185224655234001391517412733557214598106328634341826261281 : Int) * 22436316697632782207665540594637449315818090602967500607086051058428161329741388730618491729423548891960229295662866101983107363525390625 = (59116590452245492360156488656960679825540243941429813058416599204495964185224655234001391517412733557214598106328634341826261281 : Int) * 22436316697632782207665540594637449315818090602967500607086051058428161329741388730618491729423548891960229295662866101983107363525390625 := rfl
  have hBridge19 : (q11EdgeS001G006082E2LogP5 * (q11EdgeS001G006082E2LogY ^ 2)) = q11EdgeS001G006082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082E2LogY ^ 2) 5 q11EdgeS001G006082E2LogP5 q11EdgeS001G006082E2LogP6 q11EdgeS001G006082E2LogP5_exact hBridge19
def q11EdgeS001G006082E2LogPositive : QI := ⟨((-976773802395 : Rat) / 549755813888), ((-488386900617 : Rat) / 274877906944)⟩
theorem q11EdgeS001G006082E2LogPositive_exact : logPos q11EdgeS001G006082E2LogArgument q11EdgeS001G006082E2LogK = q11EdgeS001G006082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G006082E2LogArgument q11EdgeS001G006082E2LogK q11EdgeS001G006082E2LogDown q11EdgeS001G006082E2LogUp q11EdgeS001G006082E2LogY q11EdgeS001G006082E2LogH0 q11EdgeS001G006082E2LogP6 q11EdgeS001G006082E2LogPositive
    q11EdgeS001G006082E2LogDown_exact q11EdgeS001G006082E2LogUp_exact q11EdgeS001G006082E2LogY_exact q11EdgeS001G006082E2LogH0_exact q11EdgeS001G006082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G006082E2LogDown = N3.frac (93012417863) (137438953472) := rfl
  have hBridge5 : q11EdgeS001G006082E2LogUp = N3.frac (744099342905) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G006082E2LogY = N3.frac (-44426535609) (230451371335) := rfl
  have hBridge7 : q11EdgeS001G006082E2LogH0 = N3.frac (32942188793539507176642066261621192475478392557486006005759182977098712066191217970665495456306208066020024253952732) (32529972279048644312957304913840617832823814928856969839024739911704781961173912806349955541769106716720015361328125) := rfl
  have hBridge8 : q11EdgeS001G006082E2LogP6 = N3.frac (59116590452245492360156488656960679825540243941429813058416599204495964185224655234001391517412733557214598106328634341826261281) (22436316697632782207665540594637449315818090602967500607086051058428161329741388730618491729423548891960229295662866101983107363525390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (93012417863 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93012417862 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G006082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (230451371335 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 230451371334 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-44426535609 : Int) * 1 < (0 : Int) * 230451371335 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44426535608 rfl
  have hBridge16 : q11EdgeS001G006082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G006082E2LogY) = N3.frac (44426535609) (230451371335) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-44426535609) (230451371335))
  have hInt18 : (230451371335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (32529972279048644312957304913840617832823814928856969839024739911704781961173912806349955541769106716720015361328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7496576721196295371093659826700304401197903925801334163475985511644073820629698932651065550516973514806086913260331933154296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-44426535609 : Int) * (32942188793539507176642066261621192475478392557486006005759182977098712066191217970665495456306208066020024253952732 : Int) * (7496576721196295371093659826700304401197903925801334163475985511644073820629698932651065550516973514806086913260331933154296875 : Int) = (-1463507323474583664731399809819251417580883666265232625334048201610822563116682110176851351317215456252801630425274707200833788 : Int) * 230451371335 * 32529972279048644312957304913840617832823814928856969839024739911704781961173912806349955541769106716720015361328125 := rfl
  have hBridge22 : (q11EdgeS001G006082E2LogY * q11EdgeS001G006082E2LogH0) = N3.frac (-1463507323474583664731399809819251417580883666265232625334048201610822563116682110176851351317215456252801630425274707200833788) (7496576721196295371093659826700304401197903925801334163475985511644073820629698932651065550516973514806086913260331933154296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (7496576721196295371093659826700304401197903925801334163475985511644073820629698932651065550516973514806086913260331933154296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7496576721196295371093659826700304401197903925801334163475985511644073820629698932651065550516973514806086913260331933154296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1463507323474583664731399809819251417580883666265232625334048201610822563116682110176851351317215456252801630425274707200833788 : Int) * (7496576721196295371093659826700304401197903925801334163475985511644073820629698932651065550516973514806086913260331933154296875 : Int) = (-2927014646949167329462799619638502835161767332530465250668096403221645126233364220353702702634430912505603260850549414401667576 : Int) * 1 * 7496576721196295371093659826700304401197903925801334163475985511644073820629698932651065550516973514806086913260331933154296875 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G006082E2LogY * q11EdgeS001G006082E2LogH0)) = N3.frac (-2927014646949167329462799619638502835161767332530465250668096403221645126233364220353702702634430912505603260850549414401667576) (7496576721196295371093659826700304401197903925801334163475985511644073820629698932651065550516973514806086913260331933154296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (230451371335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (22436316697632782207665540594637449315818090602967500607086051058428161329741388730618491729423548891960229295662866101983107363525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5170479950675833208007912579058311541976836486855137535340425484764597988021520153878346321755012611194654597466548661038493054928962629622802734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (44426535609 : Int) * (59116590452245492360156488656960679825540243941429813058416599204495964185224655234001391517412733557214598106328634341826261281 : Int) * (5170479950675833208007912579058311541976836486855137535340425484764597988021520153878346321755012611194654597466548661038493054928962629622802734375 : Int) = (2626345310809353780348229696130868227982211555126478100213958241715221025771671817418111047803887350929623581625433041843484674891684455129 : Int) * 230451371335 * 22436316697632782207665540594637449315818090602967500607086051058428161329741388730618491729423548891960229295662866101983107363525390625 := rfl
  have hBridge32 : ((-q11EdgeS001G006082E2LogY) * q11EdgeS001G006082E2LogP6) = N3.frac (2626345310809353780348229696130868227982211555126478100213958241715221025771671817418111047803887350929623581625433041843484674891684455129) (5170479950675833208007912579058311541976836486855137535340425484764597988021520153878346321755012611194654597466548661038493054928962629622802734375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (230451371335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (230451371335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (53107834550182059682225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-44426535609 : Int) * (-44426535609 : Int) * (53107834550182059682225 : Int) = (1973717066217745000881 : Int) * 230451371335 * 230451371335 := rfl
  have hBridge37 : (q11EdgeS001G006082E2LogY * q11EdgeS001G006082E2LogY) = N3.frac (1973717066217745000881) (53107834550182059682225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G006082E2LogY ^ 2) = (q11EdgeS001G006082E2LogY * q11EdgeS001G006082E2LogY) := pow_two q11EdgeS001G006082E2LogY
  have hBridge39 : (q11EdgeS001G006082E2LogY ^ 2) = N3.frac (1973717066217745000881) (53107834550182059682225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (53107834550182059682225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (53107834550182059682225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 53107834550182059682225 - (1973717066217745000881 : Int) * 1) * (53107834550182059682225 : Int) = (51134117483964314681344 : Int) * 1 * 53107834550182059682225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G006082E2LogY ^ 2)) = N3.frac (51134117483964314681344) (53107834550182059682225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (5170479950675833208007912579058311541976836486855137535340425484764597988021520153878346321755012611194654597466548661038493054928962629622802734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (53107834550182059682225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4978322529729913802622643346443899614120504202297419395966394947731381051907287144272543262921182653054321031630599519496110710762923622400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (51134117483964314681344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (2626345310809353780348229696130868227982211555126478100213958241715221025771671817418111047803887350929623581625433041843484674891684455129 : Int) * 53107834550182059682225 * (4978322529729913802622643346443899614120504202297419395966394947731381051907287144272543262921182653054321031630599519496110710762923622400000000000 : Int) = (2626345310809353780348229696130868227982211555126478100213958241715221025771671817418111047803887350929623581625433041843484674891684455129 : Int) * 5170479950675833208007912579058311541976836486855137535340425484764597988021520153878346321755012611194654597466548661038493054928962629622802734375 * (51134117483964314681344 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G006082E2LogY) * q11EdgeS001G006082E2LogP6) / ((1 : Rat) - (q11EdgeS001G006082E2LogY ^ 2))) = N3.frac (2626345310809353780348229696130868227982211555126478100213958241715221025771671817418111047803887350929623581625433041843484674891684455129) (4978322529729913802622643346443899614120504202297419395966394947731381051907287144272543262921182653054321031630599519496110710762923622400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4978322529729913802622643346443899614120504202297419395966394947731381051907287144272543262921182653054321031630599519496110710762923622400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2489161264864956901311321673221949807060252101148709697983197473865690525953643572136271631460591326527160515815299759748055355381461811200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (2626345310809353780348229696130868227982211555126478100213958241715221025771671817418111047803887350929623581625433041843484674891684455129 : Int) * (2489161264864956901311321673221949807060252101148709697983197473865690525953643572136271631460591326527160515815299759748055355381461811200000000000 : Int) = (2626345310809353780348229696130868227982211555126478100213958241715221025771671817418111047803887350929623581625433041843484674891684455129 : Int) * 1 * 4978322529729913802622643346443899614120504202297419395966394947731381051907287144272543262921182653054321031630599519496110710762923622400000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G006082E2LogY) * q11EdgeS001G006082E2LogP6) / ((1 : Rat) - (q11EdgeS001G006082E2LogY ^ 2)))) = N3.frac (2626345310809353780348229696130868227982211555126478100213958241715221025771671817418111047803887350929623581625433041843484674891684455129) (2489161264864956901311321673221949807060252101148709697983197473865690525953643572136271631460591326527160515815299759748055355381461811200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge61 : (q11EdgeS001G006082E2LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS001G006082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge62 : (q11EdgeS001G006082E2LogK : Rat) = N3.frac (-2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (-2 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hBridge66 : (q11EdgeS001G006082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((744099342905 : Int) * 137438953472 - (93012417863 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge71 : (q11EdgeS001G006082E2LogUp - q11EdgeS001G006082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (744099342904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (93012417863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 137438953472 * (744099342904 : Int) = (1 : Int) * 1099511627776 * (93012417863 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G006082E2LogUp - q11EdgeS001G006082E2LogDown) / q11EdgeS001G006082E2LogDown) = N3.frac (1) (744099342904) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (7496576721196295371093659826700304401197903925801334163475985511644073820629698932651065550516973514806086913260331933154296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2489161264864956901311321673221949807060252101148709697983197473865690525953643572136271631460591326527160515815299759748055355381461811200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (38333083478920336280194353767618027028727882357690129348941241097531634099686111010898583124493106428518271943555616300120052472874511892480000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-2927014646949167329462799619638502835161767332530465250668096403221645126233364220353702702634430912505603260850549414401667576 : Int) * 2489161264864956901311321673221949807060252101148709697983197473865690525953643572136271631460591326527160515815299759748055355381461811200000000000 - (2626345310809353780348229696130868227982211555126478100213958241715221025771671817418111047803887350929623581625433041843484674891684455129 : Int) * 7496576721196295371093659826700304401197903925801334163475985511644073820629698932651065550516973514806086913260331933154296875) * (38333083478920336280194353767618027028727882357690129348941241097531634099686111010898583124493106428518271943555616300120052472874511892480000000000 : Int) = (-14967031123884023081497865215738734624545792846674717751775009763862498126367500254163957096608417706336849591399754378452999529514854101429206299201 : Int) * 7496576721196295371093659826700304401197903925801334163475985511644073820629698932651065550516973514806086913260331933154296875 * 2489161264864956901311321673221949807060252101148709697983197473865690525953643572136271631460591326527160515815299759748055355381461811200000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G006082E2LogY * q11EdgeS001G006082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G006082E2LogY) * q11EdgeS001G006082E2LogP6) / ((1 : Rat) - (q11EdgeS001G006082E2LogY ^ 2))))) = N3.frac (-14967031123884023081497865215738734624545792846674717751775009763862498126367500254163957096608417706336849591399754378452999529514854101429206299201) (38333083478920336280194353767618027028727882357690129348941241097531634099686111010898583124493106428518271943555616300120052472874511892480000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G006082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (38333083478920336280194353767618027028727882357690129348941241097531634099686111010898583124493106428518271943555616300120052472874511892480000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1871732591744157044931364930059473976012103630746588347116271537965411821273735889204032379125639962329993747243926577154299437152075776000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-14967031123884023081497865215738734624545792846674717751775009763862498126367500254163957096608417706336849591399754378452999529514854101429206299201 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 38333083478920336280194353767618027028727882357690129348941241097531634099686111010898583124493106428518271943555616300120052472874511892480000000000) * (1871732591744157044931364930059473976012103630746588347116271537965411821273735889204032379125639962329993747243926577154299437152075776000000000000000000000 : Int) = (-3325584404055142809332754917265841467771956765661889122035357906683862532932744690570818358761415859511506080602855515968522031059065292513055954054778744861 : Int) * 38333083478920336280194353767618027028727882357690129348941241097531634099686111010898583124493106428518271943555616300120052472874511892480000000000 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G006082E2LogY * q11EdgeS001G006082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G006082E2LogY) * q11EdgeS001G006082E2LogP6) / ((1 : Rat) - (q11EdgeS001G006082E2LogY ^ 2))))) + ((q11EdgeS001G006082E2LogK : Rat) * L2.hi)) = N3.frac (-3325584404055142809332754917265841467771956765661889122035357906683862532932744690570818358761415859511506080602855515968522031059065292513055954054778744861) (1871732591744157044931364930059473976012103630746588347116271537965411821273735889204032379125639962329993747243926577154299437152075776000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (7496576721196295371093659826700304401197903925801334163475985511644073820629698932651065550516973514806086913260331933154296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2489161264864956901311321673221949807060252101148709697983197473865690525953643572136271631460591326527160515815299759748055355381461811200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (191665417394601681400971768838090135143639411788450646744706205487658170498430555054492915622465532142591359717778081500600262364372559462400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-2927014646949167329462799619638502835161767332530465250668096403221645126233364220353702702634430912505603260850549414401667576 : Int) * 2489161264864956901311321673221949807060252101148709697983197473865690525953643572136271631460591326527160515815299759748055355381461811200000000000 + (2626345310809353780348229696130868227982211555126478100213958241715221025771671817418111047803887350929623581625433041843484674891684455129 : Int) * 7496576721196295371093659826700304401197903925801334163475985511644073820629698932651065550516973514806086913260331933154296875) * (191665417394601681400971768838090135143639411788450646744706205487658170498430555054492915622465532142591359717778081500600262364372559462400000000000 : Int) = (-74835155214962937542848843905066299918575257124113009269397421386362921407693463301982325600652987169885595913836740321948309203677630573826625406139 : Int) * 7496576721196295371093659826700304401197903925801334163475985511644073820629698932651065550516973514806086913260331933154296875 * 2489161264864956901311321673221949807060252101148709697983197473865690525953643572136271631460591326527160515815299759748055355381461811200000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G006082E2LogY * q11EdgeS001G006082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G006082E2LogY) * q11EdgeS001G006082E2LogP6) / ((1 : Rat) - (q11EdgeS001G006082E2LogY ^ 2))))) = N3.frac (-74835155214962937542848843905066299918575257124113009269397421386362921407693463301982325600652987169885595913836740321948309203677630573826625406139) (191665417394601681400971768838090135143639411788450646744706205487658170498430555054492915622465532142591359717778081500600262364372559462400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (191665417394601681400971768838090135143639411788450646744706205487658170498430555054492915622465532142591359717778081500600262364372559462400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (744099342904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (191665417394601681400971768838090135143639411788450646744706205487658170498430555054492915622465532142591359717778081500600262364372559462400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-74835155214962937542848843905066299918575257124113009269397421386362921407693463301982325600652987169885595913836740321948309203677630573826625406139 : Int) * 744099342904 + (1 : Int) * 191665417394601681400971768838090135143639411788450646744706205487658170498430555054492915622465532142591359717778081500600262364372559462400000000000) * (191665417394601681400971768838090135143639411788450646744706205487658170498430555054492915622465532142591359717778081500600262364372559462400000000000 : Int) = (-74835155214705357128052899916144672296906242444141890384716887459760546404062414307967810984316487704933414816724817801354815488581613268226625406139 : Int) * 191665417394601681400971768838090135143639411788450646744706205487658170498430555054492915622465532142591359717778081500600262364372559462400000000000 * 744099342904 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G006082E2LogY * q11EdgeS001G006082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G006082E2LogY) * q11EdgeS001G006082E2LogP6) / ((1 : Rat) - (q11EdgeS001G006082E2LogY ^ 2))))) + ((q11EdgeS001G006082E2LogUp - q11EdgeS001G006082E2LogDown) / q11EdgeS001G006082E2LogDown)) = N3.frac (-74835155214705357128052899916144672296906242444141890384716887459760546404062414307967810984316487704933414816724817801354815488581613268226625406139) (191665417394601681400971768838090135143639411788450646744706205487658170498430555054492915622465532142591359717778081500600262364372559462400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G006082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (191665417394601681400971768838090135143639411788450646744706205487658170498430555054492915622465532142591359717778081500600262364372559462400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1871732591744157044931364930059473976012103630746588347116271537965411821273735889204032379125639962329993747243926577154299437152075776000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-74835155214705357128052899916144672296906242444141890384716887459760546404062414307967810984316487704933414816724817801354815488581613268226625406139 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 191665417394601681400971768838090135143639411788450646744706205487658170498430555054492915622465532142591359717778081500600262364372559462400000000000) * (1871732591744157044931364930059473976012103630746588347116271537965411821273735889204032379125639962329993747243926577154299437152075776000000000000000000000 : Int) = (-3325584400102850248006390102838710567492419018328804369648195404895494900889146063873286221654751192159359410959116403124817295918164771009925030084126937059 : Int) * 191665417394601681400971768838090135143639411788450646744706205487658170498430555054492915622465532142591359717778081500600262364372559462400000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G006082E2LogY * q11EdgeS001G006082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G006082E2LogY) * q11EdgeS001G006082E2LogP6) / ((1 : Rat) - (q11EdgeS001G006082E2LogY ^ 2))))) + ((q11EdgeS001G006082E2LogUp - q11EdgeS001G006082E2LogDown) / q11EdgeS001G006082E2LogDown)) + ((q11EdgeS001G006082E2LogK : Rat) * L2.lo)) = N3.frac (-3325584400102850248006390102838710567492419018328804369648195404895494900889146063873286221654751192159359410959116403124817295918164771009925030084126937059) (1871732591744157044931364930059473976012103630746588347116271537965411821273735889204032379125639962329993747243926577154299437152075776000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1871732591744157044931364930059473976012103630746588347116271537965411821273735889204032379125639962329993747243926577154299437152075776000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-1953547604790 : Int) * 1871732591744157044931364930059473976012103630746588347116271537965411821273735889204032379125639962329993747243926577154299437152075776000000000000000000000 ≤ (-3325584404055142809332754917265841467771956765661889122035357906683862532932744690570818358761415859511506080602855515968522031059065292513055954054778744861 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27958049673405545657698533477736516660374356793484422854209499357791428656341604310039971706929619081900918114780152212262209284829265061554766355695140864 rfl
  have hInt115 : (-3325584404055142809332754917265841467771956765661889122035357906683862532932744690570818358761415859511506080602855515968522031059065292513055954054778744861 : Int) * 1099511627776 < ((-1953547604790 : Int)+1) * 1871732591744157044931364930059473976012103630746588347116271537965411821273735889204032379125639962329993747243926577154299437152075776000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1843774542070751499273666396581737459351729273953103924262062038607620392617394284893992407418710343248092829129146424942037227867246510938445233644304859135 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G006082E2LogY * q11EdgeS001G006082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G006082E2LogY) * q11EdgeS001G006082E2LogP6) / ((1 : Rat) - (q11EdgeS001G006082E2LogY ^ 2))))) + ((q11EdgeS001G006082E2LogK : Rat) * L2.hi))) = N3.frac (-1953547604790) 1099511627776 := root129_rdn_cert (-1953547604790 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1871732591744157044931364930059473976012103630746588347116271537965411821273735889204032379125639962329993747243926577154299437152075776000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-1953547602468 : Int)-1) * 1871732591744157044931364930059473976012103630746588347116271537965411821273735889204032379125639962329993747243926577154299437152075776000000000000000000000 < (-3325584400102850248006390102838710567492419018328804369648195404895494900889146063873286221654751192159359410959116403124817295918164771009925030084126937059 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1328240162412586955546560969221520187604066350536874873144576051804697693317074033971767359640925599051331534821136186173749691711725664475821214449811849215 rfl
  have hInt119 : (-3325584400102850248006390102838710567492419018328804369648195404895494900889146063873286221654751192159359410959116403124817295918164771009925030084126937059 : Int) * 1099511627776 ≤ (-1953547602468 : Int) * 1871732591744157044931364930059473976012103630746588347116271537965411821273735889204032379125639962329993747243926577154299437152075776000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 543492429331570089384803960837953788408037280209713473971695486160714127956661855232265019484714363278662212422790390980549745440350111524178785550188150784 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G006082E2LogY * q11EdgeS001G006082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G006082E2LogY) * q11EdgeS001G006082E2LogP6) / ((1 : Rat) - (q11EdgeS001G006082E2LogY ^ 2))))) + ((q11EdgeS001G006082E2LogUp - q11EdgeS001G006082E2LogDown) / q11EdgeS001G006082E2LogDown)) + ((q11EdgeS001G006082E2LogK : Rat) * L2.lo))) = N3.frac (-1953547602468) 1099511627776 := root129_rup_cert (-1953547602468 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G006082E2LogPositive.lo = N3.frac (-976773802395) (549755813888) := rfl
  have hBridge122 : q11EdgeS001G006082E2LogPositive.hi = N3.frac (-488386900617) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-1953547604790 : Int) * 549755813888 = (-976773802395 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G006082E2LogY * q11EdgeS001G006082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G006082E2LogY) * q11EdgeS001G006082E2LogP6) / ((1 : Rat) - (q11EdgeS001G006082E2LogY ^ 2))))) + ((q11EdgeS001G006082E2LogK : Rat) * L2.hi))) = q11EdgeS001G006082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-1953547602468 : Int) * 274877906944 = (-488386900617 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G006082E2LogY * q11EdgeS001G006082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G006082E2LogY) * q11EdgeS001G006082E2LogP6) / ((1 : Rat) - (q11EdgeS001G006082E2LogY ^ 2))))) + ((q11EdgeS001G006082E2LogUp - q11EdgeS001G006082E2LogDown) / q11EdgeS001G006082E2LogDown)) + ((q11EdgeS001G006082E2LogK : Rat) * L2.lo))) = q11EdgeS001G006082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G006082E2LogValue : QI := ⟨((-976773802395 : Rat) / 549755813888), ((-488386900617 : Rat) / 274877906944)⟩
theorem q11EdgeS001G006082E2LogValue_exact : logI q11EdgeS001G006082E2LogArgument = q11EdgeS001G006082E2LogValue := by
  refine q11LogI082_exact q11EdgeS001G006082E2LogArgument q11EdgeS001G006082E2LogK q11EdgeS001G006082E2LogPositive q11EdgeS001G006082E2LogValue q11EdgeS001G006082E2LogK_exact q11EdgeS001G006082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G006082E2LogArgument = N3.frac (4240491410356555444086191396212062723817121) (25063694290973776644765473509653828025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25063694290973776644765473509653828025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25063694290973776644765473509653828024999999 rfl
  have hInt7 : (0 : Int) * 25063694290973776644765473509653828025000000 < (4240491410356555444086191396212062723817121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4240491410356555444086191396212062723817120 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G006082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G006082E2LogPositive.lo = N3.frac (-976773802395) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G006082E2LogPositive.hi = N3.frac (-488386900617) (274877906944) := rfl
  have hBridge11 : q11EdgeS001G006082E2LogValue.lo = N3.frac (-976773802395) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G006082E2LogValue.hi = N3.frac (-488386900617) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-976773802395 : Int) * 549755813888 = (-976773802395 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G006082E2LogPositive.lo = q11EdgeS001G006082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-488386900617 : Int) * 274877906944 = (-488386900617 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS001G006082E2LogPositive.hi = q11EdgeS001G006082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G006082E2AtanMagnitude : Rat := ((2018313165741221079761 : Rat) / 408538095350000000000)
def q11EdgeS001G006082E2AtanReduced : Rat := ((408538095350000000000 : Rat) / 2018313165741221079761)
def q11EdgeS001G006082E2AtanRatio : Rat := ((-384160784341221079761 : Rat) / 8481790758314884319044)
def q11EdgeS001G006082E2AtanDown : Rat := ((-24899768301 : Rat) / 549755813888)
def q11EdgeS001G006082E2AtanUp : Rat := ((-49799536601 : Rat) / 1099511627776)
def q11EdgeS001G006082E2AtanIndex : Nat := 1
theorem q11EdgeS001G006082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G006082E2AtanArgument = q11EdgeS001G006082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS001G006082E2AtanArgument = N3.frac (2018313165741221079761) (408538095350000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (408538095350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 408538095349999999999 rfl
  have hInt5 : (0 : Int) * 408538095350000000000 ≤ (2018313165741221079761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2018313165741221079761 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G006082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G006082E2AtanMagnitude = N3.frac (2018313165741221079761) (408538095350000000000) := rfl
  have hInt8 : (408538095350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (408538095350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2018313165741221079761 : Int) * 408538095350000000000 = (2018313165741221079761 : Int) * 408538095350000000000 := rfl
  have hBridge11 : q11EdgeS001G006082E2AtanArgument = q11EdgeS001G006082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G006082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS001G006082E2AtanMagnitude = q11EdgeS001G006082E2AtanReduced := by
  have hBridge1 : q11EdgeS001G006082E2AtanMagnitude = N3.frac (2018313165741221079761) (408538095350000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (408538095350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 408538095349999999999 rfl
  have hInt5 : (1 : Int) * 408538095350000000000 < (2018313165741221079761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1609775070391221079760 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G006082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (408538095350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2018313165741221079761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2018313165741221079761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 408538095350000000000 * (2018313165741221079761 : Int) = (408538095350000000000 : Int) * 1 * (2018313165741221079761 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G006082E2AtanMagnitude) = N3.frac (408538095350000000000) (2018313165741221079761) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G006082E2AtanReduced = N3.frac (408538095350000000000) (2018313165741221079761) := rfl
  have hInt14 : (2018313165741221079761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2018313165741221079761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (408538095350000000000 : Int) * 2018313165741221079761 = (408538095350000000000 : Int) * 2018313165741221079761 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G006082E2AtanMagnitude) = q11EdgeS001G006082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G006082E2AtanIndex_exact : atIdx q11EdgeS001G006082E2AtanReduced = q11EdgeS001G006082E2AtanIndex := by
  have hBridge1 : q11EdgeS001G006082E2AtanReduced = N3.frac (408538095350000000000) (2018313165741221079761) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (2018313165741221079761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2018313165741221079760 rfl
  have hInt12 : (1 : Int) * 2018313165741221079761 ≤ (408538095350000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1249991597058778920239 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS001G006082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (2018313165741221079761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2018313165741221079760 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (408538095350000000000 : Int) * 8 < (3 : Int) * 2018313165741221079761 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2786634734423663239282 rfl
  have hBridge25 : q11EdgeS001G006082E2AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS001G006082E2AtanIndex]
theorem q11EdgeS001G006082E2AtanRatio_exact : (q11EdgeS001G006082E2AtanReduced - (q11EdgeS001G006082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS001G006082E2AtanReduced * ((q11EdgeS001G006082E2AtanIndex : Rat) / 4)) = q11EdgeS001G006082E2AtanRatio := by
  have hBridge1 : q11EdgeS001G006082E2AtanReduced = N3.frac (408538095350000000000) (2018313165741221079761) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS001G006082E2AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS001G006082E2AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS001G006082E2AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G006082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2018313165741221079761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8073252662964884319044 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((408538095350000000000 : Int) * 4 - (1 : Int) * 2018313165741221079761) * (8073252662964884319044 : Int) = (-384160784341221079761 : Int) * 2018313165741221079761 * 4 := rfl
  have hBridge16 : (q11EdgeS001G006082E2AtanReduced - ((q11EdgeS001G006082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (-384160784341221079761) (8073252662964884319044) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2018313165741221079761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2018313165741221079761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (408538095350000000000 : Int) * (1 : Int) * (2018313165741221079761 : Int) = (102134523837500000000 : Int) * 2018313165741221079761 * 4 := rfl
  have hBridge22 : (q11EdgeS001G006082E2AtanReduced * ((q11EdgeS001G006082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (102134523837500000000) (2018313165741221079761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2018313165741221079761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2018313165741221079761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 2018313165741221079761 + (102134523837500000000 : Int) * 1) * (2018313165741221079761 : Int) = (2120447689578721079761 : Int) * 1 * 2018313165741221079761 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G006082E2AtanReduced * ((q11EdgeS001G006082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2120447689578721079761) (2018313165741221079761) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8073252662964884319044 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2018313165741221079761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8481790758314884319044 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2120447689578721079761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-384160784341221079761 : Int) * 2018313165741221079761 * (8481790758314884319044 : Int) = (-384160784341221079761 : Int) * 8073252662964884319044 * (2120447689578721079761 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G006082E2AtanReduced - ((q11EdgeS001G006082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G006082E2AtanReduced * ((q11EdgeS001G006082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-384160784341221079761) (8481790758314884319044) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G006082E2AtanRatio = N3.frac (-384160784341221079761) (8481790758314884319044) := rfl
  have hInt35 : (8481790758314884319044 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (8481790758314884319044 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-384160784341221079761 : Int) * 8481790758314884319044 = (-384160784341221079761 : Int) * 8481790758314884319044 := rfl
  have hBridge38 : ((q11EdgeS001G006082E2AtanReduced - ((q11EdgeS001G006082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G006082E2AtanReduced * ((q11EdgeS001G006082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G006082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G006082E2AtanDown_exact : rdn q11EdgeS001G006082E2AtanRatio = q11EdgeS001G006082E2AtanDown := by
  have hBridge1 : q11EdgeS001G006082E2AtanRatio = N3.frac (-384160784341221079761) (8481790758314884319044) := rfl
  have hInt2 : 0 < (8481790758314884319044 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-49799536602 : Int) * 8481790758314884319044 ≤ (-384160784341221079761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 486536264126084606952 rfl
  have hInt4 : (-384160784341221079761 : Int) * 1099511627776 < ((-49799536602 : Int)+1) * 8481790758314884319044 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7995254494188799712091 rfl
  have hBridge5 : (rdn q11EdgeS001G006082E2AtanRatio) = N3.frac (-49799536602) 1099511627776 := root129_rdn_cert (-49799536602 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G006082E2AtanDown = N3.frac (-24899768301) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-49799536602 : Int) * 549755813888 = (-24899768301 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G006082E2AtanRatio) = q11EdgeS001G006082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G006082E2AtanUp_exact : rup q11EdgeS001G006082E2AtanRatio = q11EdgeS001G006082E2AtanUp := by
  have hBridge1 : q11EdgeS001G006082E2AtanRatio = N3.frac (-384160784341221079761) (8481790758314884319044) := rfl
  have hInt2 : 0 < (8481790758314884319044 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-49799536601 : Int)-1) * 8481790758314884319044 < (-384160784341221079761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 486536264126084606951 rfl
  have hInt4 : (-384160784341221079761 : Int) * 1099511627776 ≤ (-49799536601 : Int) * 8481790758314884319044 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7995254494188799712092 rfl
  have hBridge5 : (rup q11EdgeS001G006082E2AtanRatio) = N3.frac (-49799536601) 1099511627776 := root129_rup_cert (-49799536601 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G006082E2AtanUp = N3.frac (-49799536601) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-49799536601 : Int) * 1099511627776 = (-49799536601 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G006082E2AtanRatio) = q11EdgeS001G006082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G006082E2AtanH0 : Rat := ((970202369915098546741377010748566226049715159611068820229186554923241952611166241438137222258340541339617773006830283333 : Rat) / (385 * 2 ^ 390))
def q11EdgeS001G006082E2AtanH1 : Rat := ((3208376174923115299925759804215173040094414042568231169539514819014765536414095220894158931370121 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS001G006082E2AtanH2 : Rat := ((2122628018637302857719279393042184144266163737316147844838134718230669813 : Rat) / (385 * 2 ^ 234))
def q11EdgeS001G006082E2AtanH3 : Rat := ((1003181900468075859013295892661348027384053214071 : Rat) / (77 * 2 ^ 156))
def q11EdgeS001G006082E2AtanH4 : Rat := ((3318966017787238870602575 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G006082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G006082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G006082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G006082E2AtanP1 : Rat := ((619998461443484426601 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G006082E2AtanP2 : Rat := ((384398092192287845136853358759617756413201 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G006082E2AtanP3 : Rat := ((238326225741029147556270526848503176107387521380507535911959801 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G006082E2AtanP4 : Rat := ((147761893281070625607770435369351604321636840637631345783854320616141168964647066401 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G006082E2AtanP5 : Rat := ((91612146494240126824358620495344379907112816087974240919285670037984688778987923920341169944184257733001 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G006082E2AtanP6 : Rat := ((56799389875963984253232057013102775057378437841053902861793964848651955083848207560963510217249611447878019626871748639959601 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G006082E2AtanH6_exact : hsum (-q11EdgeS001G006082E2AtanDown ^ 2) 6 0 = q11EdgeS001G006082E2AtanH6 := by
  have hBridge1 : q11EdgeS001G006082E2AtanDown = N3.frac (-24899768301) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-24899768301 : Int) * (-24899768301 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (619998461443484426601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G006082E2AtanDown * q11EdgeS001G006082E2AtanDown) = N3.frac (619998461443484426601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082E2AtanDown ^ 2) = (q11EdgeS001G006082E2AtanDown * q11EdgeS001G006082E2AtanDown) := pow_two q11EdgeS001G006082E2AtanDown
  have hBridge8 : (q11EdgeS001G006082E2AtanDown ^ 2) = N3.frac (619998461443484426601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G006082E2AtanDown ^ 2)) = N3.frac (-619998461443484426601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (619998461443484426601) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G006082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G006082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G006082E2AtanH5_exact : hsum (-q11EdgeS001G006082E2AtanDown ^ 2) 5 1 = q11EdgeS001G006082E2AtanH5 := by
  have hBridge1 : q11EdgeS001G006082E2AtanDown = N3.frac (-24899768301) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-24899768301 : Int) * (-24899768301 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (619998461443484426601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G006082E2AtanDown * q11EdgeS001G006082E2AtanDown) = N3.frac (619998461443484426601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082E2AtanDown ^ 2) = (q11EdgeS001G006082E2AtanDown * q11EdgeS001G006082E2AtanDown) := pow_two q11EdgeS001G006082E2AtanDown
  have hBridge8 : (q11EdgeS001G006082E2AtanDown ^ 2) = N3.frac (619998461443484426601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G006082E2AtanDown ^ 2)) = N3.frac (-619998461443484426601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (619998461443484426601) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G006082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G006082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-619998461443484426601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G006082E2AtanDown ^ 2)) * q11EdgeS001G006082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G006082E2AtanDown ^ 2)) * q11EdgeS001G006082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G006082E2AtanDown ^ 2)) * q11EdgeS001G006082E2AtanH6)) = q11EdgeS001G006082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G006082E2AtanDown ^ 2) 5 0 q11EdgeS001G006082E2AtanH6 q11EdgeS001G006082E2AtanH5 q11EdgeS001G006082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_6844ce625ce71d9a : q11EdgeS001G006082E2AtanH4 = N3.frac (3318966017787238870602575) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G006082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082E2AtanH4_exact : hsum (-q11EdgeS001G006082E2AtanDown ^ 2) 4 2 = q11EdgeS001G006082E2AtanH4 := by
  have hBridge1 : q11EdgeS001G006082E2AtanDown = N3.frac (-24899768301) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-24899768301 : Int) * (-24899768301 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (619998461443484426601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G006082E2AtanDown * q11EdgeS001G006082E2AtanDown) = N3.frac (619998461443484426601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082E2AtanDown ^ 2) = (q11EdgeS001G006082E2AtanDown * q11EdgeS001G006082E2AtanDown) := pow_two q11EdgeS001G006082E2AtanDown
  have hBridge8 : (q11EdgeS001G006082E2AtanDown ^ 2) = N3.frac (619998461443484426601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G006082E2AtanDown ^ 2)) = N3.frac (-619998461443484426601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (619998461443484426601) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G006082E2AtanH4 = N3.frac (3318966017787238870602575) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_6844ce625ce71d9a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G006082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-619998461443484426601 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-619998461443484426601 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G006082E2AtanDown ^ 2)) * q11EdgeS001G006082E2AtanH5) = N3.frac (-619998461443484426601) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-619998461443484426601 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3318966017787238870602575 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G006082E2AtanDown ^ 2)) * q11EdgeS001G006082E2AtanH5)) = N3.frac (3318966017787238870602575) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3318966017787238870602575 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3318966017787238870602575 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G006082E2AtanDown ^ 2)) * q11EdgeS001G006082E2AtanH5)) = q11EdgeS001G006082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G006082E2AtanDown ^ 2) 4 1 q11EdgeS001G006082E2AtanH5 q11EdgeS001G006082E2AtanH4 q11EdgeS001G006082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_438a7a9e06eb33bb : q11EdgeS001G006082E2AtanH3 = N3.frac (1003181900468075859013295892661348027384053214071) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G006082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082E2AtanH3_exact : hsum (-q11EdgeS001G006082E2AtanDown ^ 2) 3 3 = q11EdgeS001G006082E2AtanH3 := by
  have hBridge1 : q11EdgeS001G006082E2AtanDown = N3.frac (-24899768301) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-24899768301 : Int) * (-24899768301 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (619998461443484426601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G006082E2AtanDown * q11EdgeS001G006082E2AtanDown) = N3.frac (619998461443484426601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082E2AtanDown ^ 2) = (q11EdgeS001G006082E2AtanDown * q11EdgeS001G006082E2AtanDown) := pow_two q11EdgeS001G006082E2AtanDown
  have hBridge8 : (q11EdgeS001G006082E2AtanDown ^ 2) = N3.frac (619998461443484426601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G006082E2AtanDown ^ 2)) = N3.frac (-619998461443484426601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (619998461443484426601) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G006082E2AtanH3 = N3.frac (1003181900468075859013295892661348027384053214071) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_438a7a9e06eb33bb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G006082E2AtanH4 = N3.frac (3318966017787238870602575) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_6844ce625ce71d9a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-619998461443484426601 : Int) * (3318966017787238870602575 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-228639313845699607391061404442364089914344175 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G006082E2AtanDown ^ 2)) * q11EdgeS001G006082E2AtanH4) = N3.frac (-228639313845699607391061404442364089914344175) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-228639313845699607391061404442364089914344175 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1003181900468075859013295892661348027384053214071 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G006082E2AtanDown ^ 2)) * q11EdgeS001G006082E2AtanH4)) = N3.frac (1003181900468075859013295892661348027384053214071) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1003181900468075859013295892661348027384053214071 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1003181900468075859013295892661348027384053214071 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G006082E2AtanDown ^ 2)) * q11EdgeS001G006082E2AtanH4)) = q11EdgeS001G006082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G006082E2AtanDown ^ 2) 3 2 q11EdgeS001G006082E2AtanH4 q11EdgeS001G006082E2AtanH3 q11EdgeS001G006082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_28d011d5d806f822 : q11EdgeS001G006082E2AtanH2 = N3.frac (2122628018637302857719279393042184144266163737316147844838134718230669813) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G006082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082E2AtanH2_exact : hsum (-q11EdgeS001G006082E2AtanDown ^ 2) 2 4 = q11EdgeS001G006082E2AtanH2 := by
  have hBridge1 : q11EdgeS001G006082E2AtanDown = N3.frac (-24899768301) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-24899768301 : Int) * (-24899768301 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (619998461443484426601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G006082E2AtanDown * q11EdgeS001G006082E2AtanDown) = N3.frac (619998461443484426601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082E2AtanDown ^ 2) = (q11EdgeS001G006082E2AtanDown * q11EdgeS001G006082E2AtanDown) := pow_two q11EdgeS001G006082E2AtanDown
  have hBridge8 : (q11EdgeS001G006082E2AtanDown ^ 2) = N3.frac (619998461443484426601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G006082E2AtanDown ^ 2)) = N3.frac (-619998461443484426601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (619998461443484426601) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G006082E2AtanH2 = N3.frac (2122628018637302857719279393042184144266163737316147844838134718230669813) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_28d011d5d806f822
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G006082E2AtanH3 = N3.frac (1003181900468075859013295892661348027384053214071) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_438a7a9e06eb33bb
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-619998461443484426601 : Int) * (1003181900468075859013295892661348027384053214071 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-621971234838157762125082507827939017755565222466242830384548539902671 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G006082E2AtanDown ^ 2)) * q11EdgeS001G006082E2AtanH3) = N3.frac (-621971234838157762125082507827939017755565222466242830384548539902671) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-621971234838157762125082507827939017755565222466242830384548539902671 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2122628018637302857719279393042184144266163737316147844838134718230669813 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G006082E2AtanDown ^ 2)) * q11EdgeS001G006082E2AtanH3)) = N3.frac (2122628018637302857719279393042184144266163737316147844838134718230669813) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2122628018637302857719279393042184144266163737316147844838134718230669813 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2122628018637302857719279393042184144266163737316147844838134718230669813 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G006082E2AtanDown ^ 2)) * q11EdgeS001G006082E2AtanH3)) = q11EdgeS001G006082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G006082E2AtanDown ^ 2) 2 3 q11EdgeS001G006082E2AtanH3 q11EdgeS001G006082E2AtanH2 q11EdgeS001G006082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e5b6b6af2209066d : q11EdgeS001G006082E2AtanH1 = N3.frac (3208376174923115299925759804215173040094414042568231169539514819014765536414095220894158931370121) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G006082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082E2AtanH1_exact : hsum (-q11EdgeS001G006082E2AtanDown ^ 2) 1 5 = q11EdgeS001G006082E2AtanH1 := by
  have hBridge1 : q11EdgeS001G006082E2AtanDown = N3.frac (-24899768301) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-24899768301 : Int) * (-24899768301 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (619998461443484426601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G006082E2AtanDown * q11EdgeS001G006082E2AtanDown) = N3.frac (619998461443484426601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082E2AtanDown ^ 2) = (q11EdgeS001G006082E2AtanDown * q11EdgeS001G006082E2AtanDown) := pow_two q11EdgeS001G006082E2AtanDown
  have hBridge8 : (q11EdgeS001G006082E2AtanDown ^ 2) = N3.frac (619998461443484426601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G006082E2AtanDown ^ 2)) = N3.frac (-619998461443484426601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (619998461443484426601) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G006082E2AtanH1 = N3.frac (3208376174923115299925759804215173040094414042568231169539514819014765536414095220894158931370121) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e5b6b6af2209066d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G006082E2AtanH2 = N3.frac (2122628018637302857719279393042184144266163737316147844838134718230669813) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_28d011d5d806f822
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-619998461443484426601 : Int) * (2122628018637302857719279393042184144266163737316147844838134718230669813 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-1316026105771959558709436192959981585769851835734553421217741333039866020232077096270464895613 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G006082E2AtanDown ^ 2)) * q11EdgeS001G006082E2AtanH2) = N3.frac (-1316026105771959558709436192959981585769851835734553421217741333039866020232077096270464895613) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-1316026105771959558709436192959981585769851835734553421217741333039866020232077096270464895613 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3208376174923115299925759804215173040094414042568231169539514819014765536414095220894158931370121 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G006082E2AtanDown ^ 2)) * q11EdgeS001G006082E2AtanH2)) = N3.frac (3208376174923115299925759804215173040094414042568231169539514819014765536414095220894158931370121) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3208376174923115299925759804215173040094414042568231169539514819014765536414095220894158931370121 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3208376174923115299925759804215173040094414042568231169539514819014765536414095220894158931370121 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G006082E2AtanDown ^ 2)) * q11EdgeS001G006082E2AtanH2)) = q11EdgeS001G006082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G006082E2AtanDown ^ 2) 1 4 q11EdgeS001G006082E2AtanH2 q11EdgeS001G006082E2AtanH1 q11EdgeS001G006082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_1671246bb59592dd : q11EdgeS001G006082E2AtanH0 = N3.frac (970202369915098546741377010748566226049715159611068820229186554923241952611166241438137222258340541339617773006830283333) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G006082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082E2AtanH0_exact : hsum (-q11EdgeS001G006082E2AtanDown ^ 2) 0 6 = q11EdgeS001G006082E2AtanH0 := by
  have hBridge1 : q11EdgeS001G006082E2AtanDown = N3.frac (-24899768301) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-24899768301 : Int) * (-24899768301 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (619998461443484426601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G006082E2AtanDown * q11EdgeS001G006082E2AtanDown) = N3.frac (619998461443484426601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082E2AtanDown ^ 2) = (q11EdgeS001G006082E2AtanDown * q11EdgeS001G006082E2AtanDown) := pow_two q11EdgeS001G006082E2AtanDown
  have hBridge8 : (q11EdgeS001G006082E2AtanDown ^ 2) = N3.frac (619998461443484426601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G006082E2AtanDown ^ 2)) = N3.frac (-619998461443484426601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (619998461443484426601) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G006082E2AtanH0 = N3.frac (970202369915098546741377010748566226049715159611068820229186554923241952611166241438137222258340541339617773006830283333) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1671246bb59592dd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G006082E2AtanH1 = N3.frac (3208376174923115299925759804215173040094414042568231169539514819014765536414095220894158931370121) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e5b6b6af2209066d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-619998461443484426601 : Int) * (3208376174923115299925759804215173040094414042568231169539514819014765536414095220894158931370121 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-663062764061421049178537318972418107449616013199785669059394557372631838525028027110298262023780049857540674329662907 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G006082E2AtanDown ^ 2)) * q11EdgeS001G006082E2AtanH1) = N3.frac (-663062764061421049178537318972418107449616013199785669059394557372631838525028027110298262023780049857540674329662907) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-663062764061421049178537318972418107449616013199785669059394557372631838525028027110298262023780049857540674329662907 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (970202369915098546741377010748566226049715159611068820229186554923241952611166241438137222258340541339617773006830283333 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G006082E2AtanDown ^ 2)) * q11EdgeS001G006082E2AtanH1)) = N3.frac (970202369915098546741377010748566226049715159611068820229186554923241952611166241438137222258340541339617773006830283333) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (970202369915098546741377010748566226049715159611068820229186554923241952611166241438137222258340541339617773006830283333 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (970202369915098546741377010748566226049715159611068820229186554923241952611166241438137222258340541339617773006830283333 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G006082E2AtanDown ^ 2)) * q11EdgeS001G006082E2AtanH1)) = q11EdgeS001G006082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G006082E2AtanDown ^ 2) 0 5 q11EdgeS001G006082E2AtanH1 q11EdgeS001G006082E2AtanH0 q11EdgeS001G006082E2AtanH1_exact hBridge33
theorem q11EdgeS001G006082E2AtanP0_exact : (q11EdgeS001G006082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G006082E2AtanP0 := by
  have hBridge1 : q11EdgeS001G006082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G006082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_37f6544252ac4bbb : q11EdgeS001G006082E2AtanP1 = N3.frac (619998461443484426601) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G006082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082E2AtanP1_exact : (q11EdgeS001G006082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G006082E2AtanP1 := by
  have hBridge1 : q11EdgeS001G006082E2AtanP1 = N3.frac (619998461443484426601) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_37f6544252ac4bbb
  have hBridge2 : q11EdgeS001G006082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G006082E2AtanDown = N3.frac (-24899768301) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-24899768301 : Int) * (-24899768301 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (619998461443484426601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G006082E2AtanDown * q11EdgeS001G006082E2AtanDown) = N3.frac (619998461443484426601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082E2AtanDown ^ 2) = (q11EdgeS001G006082E2AtanDown * q11EdgeS001G006082E2AtanDown) := pow_two q11EdgeS001G006082E2AtanDown
  have hBridge10 : (q11EdgeS001G006082E2AtanDown ^ 2) = N3.frac (619998461443484426601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (619998461443484426601 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (619998461443484426601 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G006082E2AtanP0 * (q11EdgeS001G006082E2AtanDown ^ 2)) = N3.frac (619998461443484426601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (619998461443484426601 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (619998461443484426601 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G006082E2AtanP0 * (q11EdgeS001G006082E2AtanDown ^ 2)) = q11EdgeS001G006082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082E2AtanDown ^ 2) 0 q11EdgeS001G006082E2AtanP0 q11EdgeS001G006082E2AtanP1 q11EdgeS001G006082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_db140d4121dc3d1f : q11EdgeS001G006082E2AtanP2 = N3.frac (384398092192287845136853358759617756413201) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G006082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082E2AtanP2_exact : (q11EdgeS001G006082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G006082E2AtanP2 := by
  have hBridge1 : q11EdgeS001G006082E2AtanP2 = N3.frac (384398092192287845136853358759617756413201) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_db140d4121dc3d1f
  have hBridge2 : q11EdgeS001G006082E2AtanP1 = N3.frac (619998461443484426601) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_37f6544252ac4bbb
  have hBridge3 : q11EdgeS001G006082E2AtanDown = N3.frac (-24899768301) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-24899768301 : Int) * (-24899768301 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (619998461443484426601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G006082E2AtanDown * q11EdgeS001G006082E2AtanDown) = N3.frac (619998461443484426601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082E2AtanDown ^ 2) = (q11EdgeS001G006082E2AtanDown * q11EdgeS001G006082E2AtanDown) := pow_two q11EdgeS001G006082E2AtanDown
  have hBridge10 : (q11EdgeS001G006082E2AtanDown ^ 2) = N3.frac (619998461443484426601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (619998461443484426601 : Int) * (619998461443484426601 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (384398092192287845136853358759617756413201 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G006082E2AtanP1 * (q11EdgeS001G006082E2AtanDown ^ 2)) = N3.frac (384398092192287845136853358759617756413201) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (384398092192287845136853358759617756413201 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (384398092192287845136853358759617756413201 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G006082E2AtanP1 * (q11EdgeS001G006082E2AtanDown ^ 2)) = q11EdgeS001G006082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082E2AtanDown ^ 2) 1 q11EdgeS001G006082E2AtanP1 q11EdgeS001G006082E2AtanP2 q11EdgeS001G006082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_16edf0c058c29d2f : q11EdgeS001G006082E2AtanP3 = N3.frac (238326225741029147556270526848503176107387521380507535911959801) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G006082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082E2AtanP3_exact : (q11EdgeS001G006082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G006082E2AtanP3 := by
  have hBridge1 : q11EdgeS001G006082E2AtanP3 = N3.frac (238326225741029147556270526848503176107387521380507535911959801) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_16edf0c058c29d2f
  have hBridge2 : q11EdgeS001G006082E2AtanP2 = N3.frac (384398092192287845136853358759617756413201) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_db140d4121dc3d1f
  have hBridge3 : q11EdgeS001G006082E2AtanDown = N3.frac (-24899768301) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-24899768301 : Int) * (-24899768301 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (619998461443484426601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G006082E2AtanDown * q11EdgeS001G006082E2AtanDown) = N3.frac (619998461443484426601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082E2AtanDown ^ 2) = (q11EdgeS001G006082E2AtanDown * q11EdgeS001G006082E2AtanDown) := pow_two q11EdgeS001G006082E2AtanDown
  have hBridge10 : (q11EdgeS001G006082E2AtanDown ^ 2) = N3.frac (619998461443484426601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (384398092192287845136853358759617756413201 : Int) * (619998461443484426601 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (238326225741029147556270526848503176107387521380507535911959801 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G006082E2AtanP2 * (q11EdgeS001G006082E2AtanDown ^ 2)) = N3.frac (238326225741029147556270526848503176107387521380507535911959801) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (238326225741029147556270526848503176107387521380507535911959801 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (238326225741029147556270526848503176107387521380507535911959801 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G006082E2AtanP2 * (q11EdgeS001G006082E2AtanDown ^ 2)) = q11EdgeS001G006082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082E2AtanDown ^ 2) 2 q11EdgeS001G006082E2AtanP2 q11EdgeS001G006082E2AtanP3 q11EdgeS001G006082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_9238a879e680ffd4 : q11EdgeS001G006082E2AtanP4 = N3.frac (147761893281070625607770435369351604321636840637631345783854320616141168964647066401) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G006082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082E2AtanP4_exact : (q11EdgeS001G006082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G006082E2AtanP4 := by
  have hBridge1 : q11EdgeS001G006082E2AtanP4 = N3.frac (147761893281070625607770435369351604321636840637631345783854320616141168964647066401) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_9238a879e680ffd4
  have hBridge2 : q11EdgeS001G006082E2AtanP3 = N3.frac (238326225741029147556270526848503176107387521380507535911959801) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_16edf0c058c29d2f
  have hBridge3 : q11EdgeS001G006082E2AtanDown = N3.frac (-24899768301) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-24899768301 : Int) * (-24899768301 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (619998461443484426601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G006082E2AtanDown * q11EdgeS001G006082E2AtanDown) = N3.frac (619998461443484426601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082E2AtanDown ^ 2) = (q11EdgeS001G006082E2AtanDown * q11EdgeS001G006082E2AtanDown) := pow_two q11EdgeS001G006082E2AtanDown
  have hBridge10 : (q11EdgeS001G006082E2AtanDown ^ 2) = N3.frac (619998461443484426601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (238326225741029147556270526848503176107387521380507535911959801 : Int) * (619998461443484426601 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (147761893281070625607770435369351604321636840637631345783854320616141168964647066401 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G006082E2AtanP3 * (q11EdgeS001G006082E2AtanDown ^ 2)) = N3.frac (147761893281070625607770435369351604321636840637631345783854320616141168964647066401) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (147761893281070625607770435369351604321636840637631345783854320616141168964647066401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (147761893281070625607770435369351604321636840637631345783854320616141168964647066401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G006082E2AtanP3 * (q11EdgeS001G006082E2AtanDown ^ 2)) = q11EdgeS001G006082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082E2AtanDown ^ 2) 3 q11EdgeS001G006082E2AtanP3 q11EdgeS001G006082E2AtanP4 q11EdgeS001G006082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_0dfafd8c778913b6 : q11EdgeS001G006082E2AtanP5 = N3.frac (91612146494240126824358620495344379907112816087974240919285670037984688778987923920341169944184257733001) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G006082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082E2AtanP5_exact : (q11EdgeS001G006082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G006082E2AtanP5 := by
  have hBridge1 : q11EdgeS001G006082E2AtanP5 = N3.frac (91612146494240126824358620495344379907112816087974240919285670037984688778987923920341169944184257733001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_0dfafd8c778913b6
  have hBridge2 : q11EdgeS001G006082E2AtanP4 = N3.frac (147761893281070625607770435369351604321636840637631345783854320616141168964647066401) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_9238a879e680ffd4
  have hBridge3 : q11EdgeS001G006082E2AtanDown = N3.frac (-24899768301) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-24899768301 : Int) * (-24899768301 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (619998461443484426601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G006082E2AtanDown * q11EdgeS001G006082E2AtanDown) = N3.frac (619998461443484426601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082E2AtanDown ^ 2) = (q11EdgeS001G006082E2AtanDown * q11EdgeS001G006082E2AtanDown) := pow_two q11EdgeS001G006082E2AtanDown
  have hBridge10 : (q11EdgeS001G006082E2AtanDown ^ 2) = N3.frac (619998461443484426601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (147761893281070625607770435369351604321636840637631345783854320616141168964647066401 : Int) * (619998461443484426601 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (91612146494240126824358620495344379907112816087974240919285670037984688778987923920341169944184257733001 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G006082E2AtanP4 * (q11EdgeS001G006082E2AtanDown ^ 2)) = N3.frac (91612146494240126824358620495344379907112816087974240919285670037984688778987923920341169944184257733001) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (91612146494240126824358620495344379907112816087974240919285670037984688778987923920341169944184257733001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (91612146494240126824358620495344379907112816087974240919285670037984688778987923920341169944184257733001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G006082E2AtanP4 * (q11EdgeS001G006082E2AtanDown ^ 2)) = q11EdgeS001G006082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082E2AtanDown ^ 2) 4 q11EdgeS001G006082E2AtanP4 q11EdgeS001G006082E2AtanP5 q11EdgeS001G006082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_1f64229180b7f794 : q11EdgeS001G006082E2AtanP6 = N3.frac (56799389875963984253232057013102775057378437841053902861793964848651955083848207560963510217249611447878019626871748639959601) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G006082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082E2AtanP6_exact : (q11EdgeS001G006082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G006082E2AtanP6 := by
  have hBridge1 : q11EdgeS001G006082E2AtanP6 = N3.frac (56799389875963984253232057013102775057378437841053902861793964848651955083848207560963510217249611447878019626871748639959601) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_1f64229180b7f794
  have hBridge2 : q11EdgeS001G006082E2AtanP5 = N3.frac (91612146494240126824358620495344379907112816087974240919285670037984688778987923920341169944184257733001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_0dfafd8c778913b6
  have hBridge3 : q11EdgeS001G006082E2AtanDown = N3.frac (-24899768301) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-24899768301 : Int) * (-24899768301 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (619998461443484426601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G006082E2AtanDown * q11EdgeS001G006082E2AtanDown) = N3.frac (619998461443484426601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082E2AtanDown ^ 2) = (q11EdgeS001G006082E2AtanDown * q11EdgeS001G006082E2AtanDown) := pow_two q11EdgeS001G006082E2AtanDown
  have hBridge10 : (q11EdgeS001G006082E2AtanDown ^ 2) = N3.frac (619998461443484426601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (91612146494240126824358620495344379907112816087974240919285670037984688778987923920341169944184257733001 : Int) * (619998461443484426601 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (56799389875963984253232057013102775057378437841053902861793964848651955083848207560963510217249611447878019626871748639959601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G006082E2AtanP5 * (q11EdgeS001G006082E2AtanDown ^ 2)) = N3.frac (56799389875963984253232057013102775057378437841053902861793964848651955083848207560963510217249611447878019626871748639959601) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (56799389875963984253232057013102775057378437841053902861793964848651955083848207560963510217249611447878019626871748639959601 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (56799389875963984253232057013102775057378437841053902861793964848651955083848207560963510217249611447878019626871748639959601 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G006082E2AtanP5 * (q11EdgeS001G006082E2AtanDown ^ 2)) = q11EdgeS001G006082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082E2AtanDown ^ 2) 5 q11EdgeS001G006082E2AtanP5 q11EdgeS001G006082E2AtanP6 q11EdgeS001G006082E2AtanP5_exact hBridge19
def q11EdgeS001G006082E2AtanSeries : QI := ⟨((-94916267391191683380225228059572463387700989438163708877056780906591193533769353921137237576609820621270203373553206504884651823967926575002133525174237661 : Rat) / (5005 * 2 ^ 507)), ((-94916267389284412821697766243439062932104246791872623836677343996599847435329995323339215129204351436965374645513943723421815232801858319129154732431689251 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS001G006082E2AtanShifted : QI := ⟨((39941778446698451760667815683563954309184809684842094270480968756572021366529172367391273957821560768659845686107547963745798683059177596611454555857217499662231733743283 : Rat) / (477313995361328125 * 2 ^ 507)), ((39941778446880343255678343459730733742512221559712618799187669656720928470249695263386627347376810039860565999364250125528742855136836099538821640285018674437485866570061 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS001G006082E2AtanPositive : QI := ⟨((274204447931978393316220645090960977099087073334112339939524655737601678330215550675857702455410290539114542860198644492665555314618644795197286378088122386536430687956659 : Rat) / (477313995361328125 * 2 ^ 507)), ((274204447932160284812231131362764975163970638433630211499288747594809028992979278729160254920344287133752199624388644402650415249273112267570523358085513184860995689959757 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS001G006082E2AtanValue : QI := ⟨((1507517462997 : Rat) / 1099511627776), ((1507517462999 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_90a64349f03eb9af : q11EdgeS001G006082E2AtanSeries.lo = N3.frac (-94916267391191683380225228059572463387700989438163708877056780906591193533769353921137237576609820621270203373553206504884651823967926575002133525174237661) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G006082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3402791c9414f78a : q11EdgeS001G006082E2AtanSeries.hi = N3.frac (-94916267389284412821697766243439062932104246791872623836677343996599847435329995323339215129204351436965374645513943723421815232801858319129154732431689251) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G006082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082E2AtanSeries_exact : atser q11EdgeS001G006082E2AtanRatio = q11EdgeS001G006082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G006082E2AtanRatio q11EdgeS001G006082E2AtanDown q11EdgeS001G006082E2AtanUp q11EdgeS001G006082E2AtanH0 q11EdgeS001G006082E2AtanP6 q11EdgeS001G006082E2AtanSeries
    q11EdgeS001G006082E2AtanDown_exact q11EdgeS001G006082E2AtanUp_exact q11EdgeS001G006082E2AtanH0_exact q11EdgeS001G006082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G006082E2AtanDown = N3.frac (-24899768301) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G006082E2AtanUp = N3.frac (-49799536601) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G006082E2AtanH0 = N3.frac (970202369915098546741377010748566226049715159611068820229186554923241952611166241438137222258340541339617773006830283333) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1671246bb59592dd
  have hBridge7 : q11EdgeS001G006082E2AtanP6 = N3.frac (56799389875963984253232057013102775057378437841053902861793964848651955083848207560963510217249611447878019626871748639959601) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_1f64229180b7f794
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-24899768301 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24899768300 rfl
  have hBridge11 : q11EdgeS001G006082E2AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-24899768301 : Int) * (970202369915098546741377010748566226049715159611068820229186554923241952611166241438137222258340541339617773006830283333 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (-24157814215967046855442106137327285596591897981362846898672166935293135459780861357202641859276419444111394699771686145421882027233 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G006082E2AtanDown * q11EdgeS001G006082E2AtanH0) = N3.frac (-24157814215967046855442106137327285596591897981362846898672166935293135459780861357202641859276419444111394699771686145421882027233) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS001G006082E2AtanDown) = N3.frac (24899768301) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-24899768301) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (24899768301 : Int) * (56799389875963984253232057013102775057378437841053902861793964848651955083848207560963510217249611447878019626871748639959601 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (1414291647549668336926290730011881220028845082715572846910430549931572213778479395722147736725161498534439826819837014577705934900407901 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS001G006082E2AtanDown) * q11EdgeS001G006082E2AtanP6) = N3.frac (1414291647549668336926290730011881220028845082715572846910430549931572213778479395722147736725161498534439826819837014577705934900407901) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1414291647549668336926290730011881220028845082715572846910430549931572213778479395722147736725161498534439826819837014577705934900407901 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (1414291647549668336926290730011881220028845082715572846910430549931572213778479395722147736725161498534439826819837014577705934900407901 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS001G006082E2AtanDown) * q11EdgeS001G006082E2AtanP6) / (13 : Rat)) = N3.frac (1414291647549668336926290730011881220028845082715572846910430549931572213778479395722147736725161498534439826819837014577705934900407901) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-24157814215967046855442106137327285596591897981362846898672166935293135459780861357202641859276419444111394699771686145421882027233 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (1414291647549668336926290730011881220028845082715572846910430549931572213778479395722147736725161498534439826819837014577705934900407901 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (-94916267391191683380225228059572463387700989438163708877056780906591193533769353921137237576609820621270203373553206504884651823967926575002133525174237661 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS001G006082E2AtanDown * q11EdgeS001G006082E2AtanH0) - (((-q11EdgeS001G006082E2AtanDown) * q11EdgeS001G006082E2AtanP6) / (13 : Rat))) = N3.frac (-94916267391191683380225228059572463387700989438163708877056780906591193533769353921137237576609820621270203373553206504884651823967926575002133525174237661) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-24157814215967046855442106137327285596591897981362846898672166935293135459780861357202641859276419444111394699771686145421882027233 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (1414291647549668336926290730011881220028845082715572846910430549931572213778479395722147736725161498534439826819837014577705934900407901 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (-94916267391191682291220659446327843954457127329015169454846067215600101412737830473826632967180685915216446095178852633365985172693425350168563651860153891 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS001G006082E2AtanDown * q11EdgeS001G006082E2AtanH0) + (((-q11EdgeS001G006082E2AtanDown) * q11EdgeS001G006082E2AtanP6) / (13 : Rat))) = N3.frac (-94916267391191682291220659446327843954457127329015169454846067215600101412737830473826632967180685915216446095178852633365985172693425350168563651860153891) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-49799536601 : Int) * 549755813888 - (-24899768301 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS001G006082E2AtanUp - q11EdgeS001G006082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-94916267391191682291220659446327843954457127329015169454846067215600101412737830473826632967180685915216446095178852633365985172693425350168563651860153891 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (-94916267389284412821697766243439062932104246791872623836677343996599847435329995323339215129204351436965374645513943723421815232801858319129154732431689251 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS001G006082E2AtanDown * q11EdgeS001G006082E2AtanH0) + (((-q11EdgeS001G006082E2AtanDown) * q11EdgeS001G006082E2AtanP6) / (13 : Rat))) + (q11EdgeS001G006082E2AtanUp - q11EdgeS001G006082E2AtanDown)) = N3.frac (-94916267389284412821697766243439062932104246791872623836677343996599847435329995323339215129204351436965374645513943723421815232801858319129154732431689251) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS001G006082E2AtanSeries.lo = N3.frac (-94916267391191683380225228059572463387700989438163708877056780906591193533769353921137237576609820621270203373553206504884651823967926575002133525174237661) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_90a64349f03eb9af
  have hBridge53 : q11EdgeS001G006082E2AtanSeries.hi = N3.frac (-94916267389284412821697766243439062932104246791872623836677343996599847435329995323339215129204351436965374645513943723421815232801858319129154732431689251) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3402791c9414f78a
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-94916267391191683380225228059572463387700989438163708877056780906591193533769353921137237576609820621270203373553206504884651823967926575002133525174237661 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (-94916267391191683380225228059572463387700989438163708877056780906591193533769353921137237576609820621270203373553206504884651823967926575002133525174237661 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS001G006082E2AtanDown * q11EdgeS001G006082E2AtanH0) - (((-q11EdgeS001G006082E2AtanDown) * q11EdgeS001G006082E2AtanP6) / (13 : Rat))) = q11EdgeS001G006082E2AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-94916267389284412821697766243439062932104246791872623836677343996599847435329995323339215129204351436965374645513943723421815232801858319129154732431689251 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (-94916267389284412821697766243439062932104246791872623836677343996599847435329995323339215129204351436965374645513943723421815232801858319129154732431689251 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS001G006082E2AtanDown * q11EdgeS001G006082E2AtanH0) + (((-q11EdgeS001G006082E2AtanDown) * q11EdgeS001G006082E2AtanP6) / (13 : Rat))) + (q11EdgeS001G006082E2AtanUp - q11EdgeS001G006082E2AtanDown)) = q11EdgeS001G006082E2AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_2c18ecc8c765958a : q11EdgeS001G006082E2AtanShifted.lo = N3.frac (39941778446698451760667815683563954309184809684842094270480968756572021366529172367391273957821560768659845686107547963745798683059177596611454555857217499662231733743283) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G006082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_956157530340cbb4 : q11EdgeS001G006082E2AtanShifted.hi = N3.frac (39941778446880343255678343459730733742512221559712618799187669656720928470249695263386627347376810039860565999364250125528742855136836099538821640285018674437485866570061) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G006082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082E2AtanShifted_exact : atanS q11EdgeS001G006082E2AtanReduced = q11EdgeS001G006082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G006082E2AtanReduced q11EdgeS001G006082E2AtanRatio q11EdgeS001G006082E2AtanIndex q11EdgeS001G006082E2AtanSeries q11EdgeS001G006082E2AtanShifted
    q11EdgeS001G006082E2AtanIndex_exact q11EdgeS001G006082E2AtanRatio_exact q11EdgeS001G006082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS001G006082E2AtanSeries.lo = N3.frac (-94916267391191683380225228059572463387700989438163708877056780906591193533769353921137237576609820621270203373553206504884651823967926575002133525174237661) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_90a64349f03eb9af
  have hBridge9 : q11EdgeS001G006082E2AtanSeries.hi = N3.frac (-94916267389284412821697766243439062932104246791872623836677343996599847435329995323339215129204351436965374645513943723421815232801858319129154732431689251) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3402791c9414f78a
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (-94916267391191683380225228059572463387700989438163708877056780906591193533769353921137237576609820621270203373553206504884651823967926575002133525174237661 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (39941778446698451760667815683563954309184809684842094270480968756572021366529172367391273957821560768659845686107547963745798683059177596611454555857217499662231733743283 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS001G006082E2AtanSeries.lo) = N3.frac (39941778446698451760667815683563954309184809684842094270480968756572021366529172367391273957821560768659845686107547963745798683059177596611454555857217499662231733743283) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (-94916267389284412821697766243439062932104246791872623836677343996599847435329995323339215129204351436965374645513943723421815232801858319129154732431689251 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (39941778446880343255678343459730733742512221559712618799187669656720928470249695263386627347376810039860565999364250125528742855136836099538821640285018674437485866570061 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS001G006082E2AtanSeries.hi) = N3.frac (39941778446880343255678343459730733742512221559712618799187669656720928470249695263386627347376810039860565999364250125528742855136836099538821640285018674437485866570061) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS001G006082E2AtanShifted.lo = N3.frac (39941778446698451760667815683563954309184809684842094270480968756572021366529172367391273957821560768659845686107547963745798683059177596611454555857217499662231733743283) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2c18ecc8c765958a
  have hBridge21 : q11EdgeS001G006082E2AtanShifted.hi = N3.frac (39941778446880343255678343459730733742512221559712618799187669656720928470249695263386627347376810039860565999364250125528742855136836099538821640285018674437485866570061) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_956157530340cbb4
  have hInt22 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (39941778446698451760667815683563954309184809684842094270480968756572021366529172367391273957821560768659845686107547963745798683059177596611454555857217499662231733743283 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (39941778446698451760667815683563954309184809684842094270480968756572021366529172367391273957821560768659845686107547963745798683059177596611454555857217499662231733743283 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS001G006082E2AtanSeries.lo) = q11EdgeS001G006082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (39941778446880343255678343459730733742512221559712618799187669656720928470249695263386627347376810039860565999364250125528742855136836099538821640285018674437485866570061 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (39941778446880343255678343459730733742512221559712618799187669656720928470249695263386627347376810039860565999364250125528742855136836099538821640285018674437485866570061 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS001G006082E2AtanSeries.hi) = q11EdgeS001G006082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS001G006082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_819ca8bc89fc415c : q11EdgeS001G006082E2AtanPositive.lo = N3.frac (274204447931978393316220645090960977099087073334112339939524655737601678330215550675857702455410290539114542860198644492665555314618644795197286378088122386536430687956659) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G006082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d79733a49b1a144b : q11EdgeS001G006082E2AtanPositive.hi = N3.frac (274204447932160284812231131362764975163970638433630211499288747594809028992979278729160254920344287133752199624388644402650415249273112267570523358085513184860995689959757) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G006082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082E2AtanPositive_exact : atanP q11EdgeS001G006082E2AtanMagnitude = q11EdgeS001G006082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G006082E2AtanMagnitude q11EdgeS001G006082E2AtanReduced q11EdgeS001G006082E2AtanShifted q11EdgeS001G006082E2AtanPositive
    q11EdgeS001G006082E2AtanReduced_exact q11EdgeS001G006082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G006082E2AtanMagnitude = N3.frac (2018313165741221079761) (408538095350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (408538095350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 408538095349999999999 rfl
  have hInt7 : (1 : Int) * 408538095350000000000 < (2018313165741221079761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1609775070391221079760 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G006082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G006082E2AtanShifted.lo = N3.frac (39941778446698451760667815683563954309184809684842094270480968756572021366529172367391273957821560768659845686107547963745798683059177596611454555857217499662231733743283) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2c18ecc8c765958a
  have hBridge24 : q11EdgeS001G006082E2AtanShifted.hi = N3.frac (39941778446880343255678343459730733742512221559712618799187669656720928470249695263386627347376810039860565999364250125528742855136836099538821640285018674437485866570061) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_956157530340cbb4
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (39941778446880343255678343459730733742512221559712618799187669656720928470249695263386627347376810039860565999364250125528742855136836099538821640285018674437485866570061 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (274204447931978393316220645090960977099087073334112339939524655737601678330215550675857702455410290539114542860198644492665555314618644795197286378088122386536430687956659 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G006082E2AtanShifted.hi) = N3.frac (274204447931978393316220645090960977099087073334112339939524655737601678330215550675857702455410290539114542860198644492665555314618644795197286378088122386536430687956659) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (39941778446698451760667815683563954309184809684842094270480968756572021366529172367391273957821560768659845686107547963745798683059177596611454555857217499662231733743283 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (274204447932160284812231131362764975163970638433630211499288747594809028992979278729160254920344287133752199624388644402650415249273112267570523358085513184860995689959757 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G006082E2AtanShifted.lo) = N3.frac (274204447932160284812231131362764975163970638433630211499288747594809028992979278729160254920344287133752199624388644402650415249273112267570523358085513184860995689959757) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G006082E2AtanPositive.lo = N3.frac (274204447931978393316220645090960977099087073334112339939524655737601678330215550675857702455410290539114542860198644492665555314618644795197286378088122386536430687956659) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_819ca8bc89fc415c
  have hBridge46 : q11EdgeS001G006082E2AtanPositive.hi = N3.frac (274204447932160284812231131362764975163970638433630211499288747594809028992979278729160254920344287133752199624388644402650415249273112267570523358085513184860995689959757) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d79733a49b1a144b
  have hInt47 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (274204447931978393316220645090960977099087073334112339939524655737601678330215550675857702455410290539114542860198644492665555314618644795197286378088122386536430687956659 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (274204447931978393316220645090960977099087073334112339939524655737601678330215550675857702455410290539114542860198644492665555314618644795197286378088122386536430687956659 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G006082E2AtanShifted.hi) = q11EdgeS001G006082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (274204447932160284812231131362764975163970638433630211499288747594809028992979278729160254920344287133752199624388644402650415249273112267570523358085513184860995689959757 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (274204447932160284812231131362764975163970638433630211499288747594809028992979278729160254920344287133752199624388644402650415249273112267570523358085513184860995689959757 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G006082E2AtanShifted.lo) = q11EdgeS001G006082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G006082E2AtanValue_exact : atanI q11EdgeS001G006082E2AtanArgument = q11EdgeS001G006082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G006082E2AtanArgument q11EdgeS001G006082E2AtanMagnitude q11EdgeS001G006082E2AtanPositive q11EdgeS001G006082E2AtanValue
    q11EdgeS001G006082E2AtanMagnitude_exact q11EdgeS001G006082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G006082E2AtanArgument = N3.frac (2018313165741221079761) (408538095350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (408538095350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 408538095349999999999 rfl
  have hInt7 : (0 : Int) * 408538095350000000000 ≤ (2018313165741221079761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2018313165741221079761 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G006082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G006082E2AtanPositive.lo = N3.frac (274204447931978393316220645090960977099087073334112339939524655737601678330215550675857702455410290539114542860198644492665555314618644795197286378088122386536430687956659) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_819ca8bc89fc415c
  have hBridge10 : q11EdgeS001G006082E2AtanPositive.hi = N3.frac (274204447932160284812231131362764975163970638433630211499288747594809028992979278729160254920344287133752199624388644402650415249273112267570523358085513184860995689959757) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d79733a49b1a144b
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1507517462997 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) ≤ (274204447931978393316220645090960977099087073334112339939524655737601678330215550675857702455410290539114542860198644492665555314618644795197286378088122386536430687956659 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 45695292588481115345446261057050067006821597689408538709430015366179384649591965120001760569929838951999815449067639382298035951836886957124130265968772440225656428560384 rfl
  have hInt13 : (274204447931978393316220645090960977099087073334112339939524655737601678330215550675857702455410290539114542860198644492665555314618644795197286378088122386536430687956659 : Int) * 1099511627776 < ((1507517462997 : Int)+1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 154296406538962610965784383872419339204656593722280173099211016095260430426157499567385529616729710688383337066294154506875943162081037752738043569295227559774343571439615 rfl
  have hBridge14 : (rdn q11EdgeS001G006082E2AtanPositive.lo) = N3.frac (1507517462997) 1099511627776 := root129_rdn_cert (1507517462997 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1507517462999 : Int)-1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) < (274204447932160284812231131362764975163970638433630211499288747594809028992979278729160254920344287133752199624388644402650415249273112267570523358085513184860995689959757 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 45695408318138959710731100472463387276301797756832531373230068672518632350727653767834226554561111012540450102452667760422579497461063942391465329351371359772639003410431 rfl
  have hInt17 : (274204447932160284812231131362764975163970638433630211499288747594809028992979278729160254920344287133752199624388644402650415249273112267570523358085513184860995689959757 : Int) * 1099511627776 ≤ (1507517462999 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 154296290809304766600499544457006018935176393654856180435410962788921182725021810919553063632098438627842702412909126128751399616456860767470708505912628640227360996589568 rfl
  have hBridge18 : (rup q11EdgeS001G006082E2AtanPositive.hi) = N3.frac (1507517462999) 1099511627776 := root129_rup_cert (1507517462999 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G006082E2AtanValue.lo = N3.frac (1507517462997) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G006082E2AtanValue.hi = N3.frac (1507517462999) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1507517462997 : Int) * 1099511627776 = (1507517462997 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G006082E2AtanPositive.lo) = q11EdgeS001G006082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1507517462999 : Int) * 1099511627776 = (1507517462999 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G006082E2AtanPositive.hi) = q11EdgeS001G006082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G006082E2 : EV := ⟨⟨((-357017080967 : Rat) / 549755813888), ((-714034161465 : Rat) / 1099511627776)⟩, ⟨((-976773802395 : Rat) / 1099511627776), ((-488386900617 : Rat) / 549755813888)⟩, ⟨((1507517462997 : Rat) / 1099511627776), ((1507517462999 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G006082E2AtU_exact : edge q11EdgeS001G006082E2U q11EdgeS001G006082Y = q11EdgeS001G006082E2 := by
  refine q11Edge082_exact q11EdgeS001G006082E2U q11EdgeS001G006082Y q11EdgeS001G006082E2LogArgument q11EdgeS001G006082E2AtanArgument q11EdgeS001G006082E2LogValue q11EdgeS001G006082E2AtanValue q11EdgeS001G006082E2
    q11EdgeS001G006082E2LogArgument_exact q11EdgeS001G006082E2AtanArgument_exact q11EdgeS001G006082E2LogValue_exact q11EdgeS001G006082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G006082E2U = N3.frac (2018313165741221079761) (5006365377294567445000) := rfl
  have hBridge5 : q11EdgeS001G006082Y = N3.frac (81707619070000000) (1001273075458913489) := rfl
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
  have hInt17 : 0 < (5006365377294567445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5006365377294567444999 rfl
  have hInt18 : (0 : Int) * 5006365377294567445000 ≤ (2018313165741221079761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2018313165741221079761 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G006082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1001273075458913489 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1001273075458913488 rfl
  have hInt22 : (0 : Int) * 1001273075458913489 ≤ (81707619070000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 81707619070000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G006082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G006082E2LogValue.lo = N3.frac (-976773802395) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G006082E2LogValue.hi = N3.frac (-488386900617) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-976773802395 : Int) * (1099511627776 : Int) = (-976773802395 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082E2LogValue.lo) = N3.frac (-976773802395) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-488386900617 : Int) * (549755813888 : Int) = (-488386900617 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082E2LogValue.hi) = N3.frac (-488386900617) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G006082E2AtanValue.lo = N3.frac (1507517462997) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G006082E2AtanValue.hi = N3.frac (1507517462999) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-976773802395 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-2076285430171 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082E2LogValue.lo) - (1 : Rat)) = N3.frac (-2076285430171) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5006365377294567445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5504556945230558242493767352320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2018313165741221079761 : Int) * (-2076285430171 : Int) * (5504556945230558242493767352320000 : Int) = (-4190594219550804029658380986869131 : Int) * 5006365377294567445000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G006082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082E2LogValue.lo) - (1 : Rat))) = N3.frac (-4190594219550804029658380986869131) (5504556945230558242493767352320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1001273075458913489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8600870226922747253896511488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (81707619070000000 : Int) * (1507517462997 : Int) * (8600870226922747253896511488 : Int) = (962309864124466379318671875 : Int) * 1001273075458913489 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G006082Y * q11EdgeS001G006082E2AtanValue.lo) = N3.frac (962309864124466379318671875) (8600870226922747253896511488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5504556945230558242493767352320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8600870226922747253896511488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5504556945230558242493767352320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-4190594219550804029658380986869131 : Int) * 8600870226922747253896511488 + (962309864124466379318671875 : Int) * 5504556945230558242493767352320000) * (5504556945230558242493767352320000 : Int) = (-3574715906511145546894430986869131 : Int) * 5504556945230558242493767352320000 * 8600870226922747253896511488 := rfl
  have hBridge57 : ((q11EdgeS001G006082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS001G006082Y * q11EdgeS001G006082E2AtanValue.lo)) = N3.frac (-3574715906511145546894430986869131) (5504556945230558242493767352320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-488386900617 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-1038142714505 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082E2LogValue.hi) - (1 : Rat)) = N3.frac (-1038142714505) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5006365377294567445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (550455694523055824249376735232000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2018313165741221079761 : Int) * (-1038142714505 : Int) * (550455694523055824249376735232000 : Int) = (-419059421720754244423282331326661 : Int) * 5006365377294567445000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS001G006082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082E2LogValue.hi) - (1 : Rat))) = N3.frac (-419059421720754244423282331326661) (550455694523055824249376735232000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1001273075458913489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8600870226922747253896511488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (81707619070000000 : Int) * (1507517462999 : Int) * (8600870226922747253896511488 : Int) = (962309864125743060866640625 : Int) * 1001273075458913489 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G006082Y * q11EdgeS001G006082E2AtanValue.hi) = N3.frac (962309864125743060866640625) (8600870226922747253896511488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (550455694523055824249376735232000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8600870226922747253896511488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (550455694523055824249376735232000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-419059421720754244423282331326661 : Int) * 8600870226922747253896511488 + (962309864125743060866640625 : Int) * 550455694523055824249376735232000) * (550455694523055824249376735232000 : Int) = (-357471590416706688527817331326661 : Int) * 550455694523055824249376735232000 * 8600870226922747253896511488 := rfl
  have hBridge77 : ((q11EdgeS001G006082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS001G006082Y * q11EdgeS001G006082E2AtanValue.hi)) = N3.frac (-357471590416706688527817331326661) (550455694523055824249376735232000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5504556945230558242493767352320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-714034161934 : Int) * 5504556945230558242493767352320000 ≤ (-3574715906511145546894430986869131 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 851715733663561630409002890297344 rfl
  have hInt80 : (-3574715906511145546894430986869131 : Int) * 1099511627776 < ((-714034161934 : Int)+1) * 5504556945230558242493767352320000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4652841211566996612084764462022655 rfl
  have hBridge81 : (rdn ((q11EdgeS001G006082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS001G006082Y * q11EdgeS001G006082E2AtanValue.lo))) = N3.frac (-714034161934) 1099511627776 := root129_rdn_cert (-714034161934 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (550455694523055824249376735232000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-714034161465 : Int)-1) * 550455694523055824249376735232000 < (-357471590416706688527817331326661 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 206081023444126991148465273176063 rfl
  have hInt84 : (-357471590416706688527817331326661 : Int) * 1099511627776 ≤ (-714034161465 : Int) * 550455694523055824249376735232000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 344374671078928833100911462055936 rfl
  have hBridge85 : (rup ((q11EdgeS001G006082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS001G006082Y * q11EdgeS001G006082E2AtanValue.hi))) = N3.frac (-714034161465) 1099511627776 := root129_rup_cert (-714034161465 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G006082E2.g.lo = N3.frac (-357017080967) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-714034161934 : Int) * 549755813888 = (-357017080967 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G006082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS001G006082Y * q11EdgeS001G006082E2AtanValue.lo))) = q11EdgeS001G006082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G006082E2.g.hi = N3.frac (-714034161465) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-714034161465 : Int) * 1099511627776 = (-714034161465 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G006082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS001G006082Y * q11EdgeS001G006082E2AtanValue.hi))) = q11EdgeS001G006082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G006082E2.l.lo = N3.frac (-976773802395) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-976773802395 : Int) * 1099511627776 = (-976773802395 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082E2LogValue.lo) = q11EdgeS001G006082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G006082E2.l.hi = N3.frac (-488386900617) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-488386900617 : Int) * 549755813888 = (-488386900617 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082E2LogValue.hi) = q11EdgeS001G006082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G006082E2.a.lo = N3.frac (1507517462997) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1507517462997 : Int) * 1099511627776 = (1507517462997 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G006082E2AtanValue.lo = q11EdgeS001G006082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G006082E2.a.hi = N3.frac (1507517462999) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1507517462999 : Int) * 1099511627776 = (1507517462999 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G006082E2AtanValue.hi = q11EdgeS001G006082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G006082E2_exact : edge (q11EdgeS001G006082X - 2) q11EdgeS001G006082Y = q11EdgeS001G006082E2 := by
  rw [q11EdgeS001G006082E2U_exact]
  exact q11EdgeS001G006082E2AtU_exact

end Li2Lean.P0.Q11Data
end
