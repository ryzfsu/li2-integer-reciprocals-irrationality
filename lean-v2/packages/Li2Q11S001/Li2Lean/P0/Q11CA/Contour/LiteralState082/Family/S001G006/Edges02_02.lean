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
def q11EdgeS001G006082P02U : Rat := ((9527861231683072247261 : Rat) / 5006365377294567445000)
def q11EdgeS001G006082P02LogArgument : Rat := ((90947043025561476218389343371560192722002121 : Rat) / 25063694290973776644765473509653828025000000)
def q11EdgeS001G006082P02AtanArgument : Rat := ((9527861231683072247261 : Rat) / 408538095350000000000)
theorem q11EdgeS001G006082P02U_exact : q11EdgeS001G006082X - pinnedEdge 2 = q11EdgeS001G006082P02U := by
  have hBridge1 : q11EdgeS001G006082X = N3.frac (12031043920330355969761) (5006365377294567445000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5006365377294567445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5006365377294567445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031043920330355969761 : Int) * 32 - (16 : Int) * 5006365377294567445000) * (5006365377294567445000 : Int) = (9527861231683072247261 : Int) * 5006365377294567445000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G006082X - pinnedEdge 2) = N3.frac (9527861231683072247261) (5006365377294567445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G006082P02U = N3.frac (9527861231683072247261) (5006365377294567445000) := rfl
  have hInt9 : (5006365377294567445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5006365377294567445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (9527861231683072247261 : Int) * 5006365377294567445000 = (9527861231683072247261 : Int) * 5006365377294567445000 := rfl
  have hBridge12 : (q11EdgeS001G006082X - pinnedEdge 2) = q11EdgeS001G006082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G006082P02LogArgument_exact : q11EdgeS001G006082P02U ^ 2 + q11EdgeS001G006082Y ^ 2 = q11EdgeS001G006082P02LogArgument := by
  have hBridge1 : q11EdgeS001G006082P02U = N3.frac (9527861231683072247261) (5006365377294567445000) := rfl
  have hInt2 : (5006365377294567445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5006365377294567445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25063694290973776644765473509653828025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9527861231683072247261 : Int) * (9527861231683072247261 : Int) * (25063694290973776644765473509653828025000000 : Int) = (90780139650209270526766843371560192722002121 : Int) * 5006365377294567445000 * 5006365377294567445000 := rfl
  have hBridge6 : (q11EdgeS001G006082P02U * q11EdgeS001G006082P02U) = N3.frac (90780139650209270526766843371560192722002121) (25063694290973776644765473509653828025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P02U ^ 2) = (q11EdgeS001G006082P02U * q11EdgeS001G006082P02U) := pow_two q11EdgeS001G006082P02U
  have hBridge8 : (q11EdgeS001G006082P02U ^ 2) = N3.frac (90780139650209270526766843371560192722002121) (25063694290973776644765473509653828025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((90780139650209270526766843371560192722002121 : Int) * 1002547771638951065790618940386153121 + (6676135014088227664900000000000000 : Int) * 25063694290973776644765473509653828025000000) * (25063694290973776644765473509653828025000000 : Int) = (90947043025561476218389343371560192722002121 : Int) * 25063694290973776644765473509653828025000000 * 1002547771638951065790618940386153121 := rfl
  have hBridge21 : ((q11EdgeS001G006082P02U ^ 2) + (q11EdgeS001G006082Y ^ 2)) = N3.frac (90947043025561476218389343371560192722002121) (25063694290973776644765473509653828025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G006082P02LogArgument = N3.frac (90947043025561476218389343371560192722002121) (25063694290973776644765473509653828025000000) := rfl
  have hInt23 : (25063694290973776644765473509653828025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25063694290973776644765473509653828025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (90947043025561476218389343371560192722002121 : Int) * 25063694290973776644765473509653828025000000 = (90947043025561476218389343371560192722002121 : Int) * 25063694290973776644765473509653828025000000 := rfl
  have hBridge26 : ((q11EdgeS001G006082P02U ^ 2) + (q11EdgeS001G006082Y ^ 2)) = q11EdgeS001G006082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G006082P02AtanArgument_exact : q11EdgeS001G006082P02U / q11EdgeS001G006082Y = q11EdgeS001G006082P02AtanArgument := by
  have hBridge1 : q11EdgeS001G006082P02U = N3.frac (9527861231683072247261) (5006365377294567445000) := rfl
  have hBridge2 : q11EdgeS001G006082Y = N3.frac (81707619070000000) (1001273075458913489) := rfl
  have hInt3 : (5006365377294567445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001273075458913489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (408538095350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (81707619070000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (9527861231683072247261 : Int) * 1001273075458913489 * (408538095350000000000 : Int) = (9527861231683072247261 : Int) * 5006365377294567445000 * (81707619070000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G006082P02U / q11EdgeS001G006082Y) = N3.frac (9527861231683072247261) (408538095350000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G006082P02AtanArgument = N3.frac (9527861231683072247261) (408538095350000000000) := rfl
  have hInt10 : (408538095350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (408538095350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (9527861231683072247261 : Int) * 408538095350000000000 = (9527861231683072247261 : Int) * 408538095350000000000 := rfl
  have hBridge13 : (q11EdgeS001G006082P02U / q11EdgeS001G006082Y) = q11EdgeS001G006082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G006082P02LogK : Int := 2
def q11EdgeS001G006082P02LogDown : Rat := ((997432084009 : Rat) / 1099511627776)
def q11EdgeS001G006082P02LogUp : Rat := ((498716042005 : Rat) / 549755813888)
def q11EdgeS001G006082P02LogY : Rat := ((-102079543767 : Rat) / 2096943711785)
theorem q11EdgeS001G006082P02LogK_exact : logRed q11EdgeS001G006082P02LogArgument = q11EdgeS001G006082P02LogK := by
  have hBridge1 : q11EdgeS001G006082P02LogArgument = N3.frac (90947043025561476218389343371560192722002121) (25063694290973776644765473509653828025000000) := rfl
  have hInt2 : (25063694290973776644765473509653828025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (3099814003200585481334928267329968986524281 : Int) * 90947043025561476218389343371560192722002121 + (-11248099112900904725575285901625471923861092 : Int) * 25063694290973776644765473509653828025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G006082P02LogArgument.num = (90947043025561476218389343371560192722002121 : Int) ∧ q11EdgeS001G006082P02LogArgument.den = (25063694290973776644765473509653828025000000 : Nat) := N3.canonical hInt2 (3099814003200585481334928267329968986524281) (-11248099112900904725575285901625471923861092) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 90947043025561476218389343371560192722002121 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (90947043025561476218389343371560192722002121 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 90947043025561476218389343371560192722002121 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25063694290973776644765473509653828025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25063694290973776644765473509653828025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25063694290973776644765473509653828025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (25063694290973776644765473509653828025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (100254777163895106579061894038615312100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (90947043025561476218389343371560192722002121 : Int) * 1 * (100254777163895106579061894038615312100000000 : Int) = (90947043025561476218389343371560192722002121 : Int) * 25063694290973776644765473509653828025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G006082P02LogArgument / pow2z (2 : Int)) = N3.frac (90947043025561476218389343371560192722002121) (100254777163895106579061894038615312100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (100254777163895106579061894038615312100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100254777163895106579061894038615312099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (90947043025561476218389343371560192722002121 : Int) * 3 ≤ (4 : Int) * 100254777163895106579061894038615312100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 128177979578895997661079546039780670233993637 rfl
  have hBridge42 : (q11EdgeS001G006082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (100254777163895106579061894038615312100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100254777163895106579061894038615312099999999 rfl
  have hInt45 : (2 : Int) * 100254777163895106579061894038615312100000000 ≤ (90947043025561476218389343371560192722002121 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 72331574748894215497044242037449953966006363 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G006082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G006082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G006082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 90947043025561476218389343371560192722002121 : Int) - (Nat.log2 25063694290973776644765473509653828025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G006082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS001G006082P02LogDown_exact : rdn (q11EdgeS001G006082P02LogArgument / pow2z q11EdgeS001G006082P02LogK) = q11EdgeS001G006082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G006082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G006082P02LogK]
  have hBridge8 : pow2z q11EdgeS001G006082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082P02LogArgument = N3.frac (90947043025561476218389343371560192722002121) (25063694290973776644765473509653828025000000) := rfl
  have hInt10 : (25063694290973776644765473509653828025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100254777163895106579061894038615312100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (90947043025561476218389343371560192722002121 : Int) * 1 * (100254777163895106579061894038615312100000000 : Int) = (90947043025561476218389343371560192722002121 : Int) * 25063694290973776644765473509653828025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G006082P02LogArgument / pow2z q11EdgeS001G006082P02LogK) = N3.frac (90947043025561476218389343371560192722002121) (100254777163895106579061894038615312100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100254777163895106579061894038615312100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (997432084009 : Int) * 100254777163895106579061894038615312100000000 ≤ (90947043025561476218389343371560192722002121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7207986207908100261139215971866101534512896 rfl
  have hInt18 : (90947043025561476218389343371560192722002121 : Int) * 1099511627776 < ((997432084009 : Int)+1) * 100254777163895106579061894038615312100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93046790955987006317922678066749210565487103 rfl
  have hBridge19 : (rdn (q11EdgeS001G006082P02LogArgument / pow2z q11EdgeS001G006082P02LogK)) = N3.frac (997432084009) 1099511627776 := root129_rdn_cert (997432084009 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G006082P02LogDown = N3.frac (997432084009) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (997432084009 : Int) * 1099511627776 = (997432084009 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G006082P02LogArgument / pow2z q11EdgeS001G006082P02LogK)) = q11EdgeS001G006082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G006082P02LogUp_exact : rup (q11EdgeS001G006082P02LogArgument / pow2z q11EdgeS001G006082P02LogK) = q11EdgeS001G006082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G006082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G006082P02LogK]
  have hBridge8 : pow2z q11EdgeS001G006082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082P02LogArgument = N3.frac (90947043025561476218389343371560192722002121) (25063694290973776644765473509653828025000000) := rfl
  have hInt10 : (25063694290973776644765473509653828025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100254777163895106579061894038615312100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (90947043025561476218389343371560192722002121 : Int) * 1 * (100254777163895106579061894038615312100000000 : Int) = (90947043025561476218389343371560192722002121 : Int) * 25063694290973776644765473509653828025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G006082P02LogArgument / pow2z q11EdgeS001G006082P02LogK) = N3.frac (90947043025561476218389343371560192722002121) (100254777163895106579061894038615312100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100254777163895106579061894038615312100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((997432084010 : Int)-1) * 100254777163895106579061894038615312100000000 < (90947043025561476218389343371560192722002121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7207986207908100261139215971866101534512895 rfl
  have hInt18 : (90947043025561476218389343371560192722002121 : Int) * 1099511627776 ≤ (997432084010 : Int) * 100254777163895106579061894038615312100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 93046790955987006317922678066749210565487104 rfl
  have hBridge19 : (rup (q11EdgeS001G006082P02LogArgument / pow2z q11EdgeS001G006082P02LogK)) = N3.frac (997432084010) 1099511627776 := root129_rup_cert (997432084010 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G006082P02LogUp = N3.frac (498716042005) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (997432084010 : Int) * 549755813888 = (498716042005 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G006082P02LogArgument / pow2z q11EdgeS001G006082P02LogK)) = q11EdgeS001G006082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G006082P02LogY_exact : logCoordinate q11EdgeS001G006082P02LogDown = q11EdgeS001G006082P02LogY := by
  have hBridge1 : q11EdgeS001G006082P02LogDown = N3.frac (997432084009) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((997432084009 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-102079543767 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G006082P02LogDown - (1 : Rat)) = N3.frac (-102079543767) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((997432084009 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2096943711785 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G006082P02LogDown + (1 : Rat)) = N3.frac (2096943711785) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2096943711785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2096943711785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-102079543767 : Int) * 1099511627776 * (2096943711785 : Int) = (-102079543767 : Int) * 1099511627776 * (2096943711785 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G006082P02LogDown - (1 : Rat)) / (q11EdgeS001G006082P02LogDown + (1 : Rat))) = N3.frac (-102079543767) (2096943711785) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G006082P02LogDown = ((q11EdgeS001G006082P02LogDown - (1 : Rat)) / (q11EdgeS001G006082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G006082P02LogDown = N3.frac (-102079543767) (2096943711785) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G006082P02LogY = N3.frac (-102079543767) (2096943711785) := rfl
  have hInt23 : (2096943711785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2096943711785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-102079543767 : Int) * 2096943711785 = (-102079543767 : Int) * 2096943711785 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G006082P02LogDown = q11EdgeS001G006082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G006082P02LogH0 : Rat := ((126678194278961098765544935960802504015310147150989049571152271155628250258306942129962971251969259553948719094351571636895068 : Rat) / 126578065434383996833273212883263150080896176796499912738254212919160160607387530442037059064102934631763257013418195048828125)
def q11EdgeS001G006082P02LogH1 : Rat := ((28827237007156217657939911443763894196033525131002265487621174428605712473436172213527957627854818861 : Rat) / 86358713271954544771483176588493485132133562534455036335128533660086287483720778963360917984152734375)
def q11EdgeS001G006082P02LogH2 : Rat := ((1311526937770869962890953908642063971626766232526492559611990515479346461408 : Rat) / 6546533014050591757999890561793436249377549554761820723298918406489318328125)
def q11EdgeS001G006082P02LogH3 : Rat := ((213079199502713869307971485442380851700301272909847 : Rat) / 1488804993044253590660180509892455506674286945798125)
def q11EdgeS001G006082P02LogH4 : Rat := ((48462684333642294443701076 : Rat) / 435320120109070661640736275)
def q11EdgeS001G006082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G006082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G006082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G006082P02LogP1 : Rat := ((10420233255678868550289 : Rat) / 4397172930394653147886225)
def q11EdgeS001G006082P02LogP2 : Rat := ((108581261102755832312451017829961488521983521 : Rat) / 19335129779795501177404941686915006580185544750625)
def q11EdgeS001G006082P02LogP3 : Rat := ((1131442067886486699320784883895055843024621930507810321208017787569 : Rat) / 85019909273384308545453124179135535706201942269634035367518420863497640625)
def q11EdgeS001G006082P02LogP4 : Rat := ((11789890262664836705739716107645956700662686967848607989180172417008297873745292195557441 : Rat) / 373847243601534825850576522028110325247331439543095395390166812381325919842947095079484493437890625)
def q11EdgeS001G006082P02LogP5 : Rat := ((122853406595824602070975314275473993337903443773882524601772710465185000161303973479872557638537240857896650449 : Rat) / 1643870979667324634198353414068352598453197101253245619977327440508573514381656239506974793040297852360561779395041494140625)
def q11EdgeS001G006082P02LogP6 : Rat := ((1280161152983249176680891358265813654953767113037257538308183882138204075400982308484298757899126412467947776341518799243101610929761 : Rat) / 7228384972854499143863674121827119986636263346053148064590427064096660832964555333821947062925646746917094837162083283396321608083800364941650390625)
theorem q11EdgeS001G006082P02LogH6_exact : hsum (q11EdgeS001G006082P02LogY ^ 2) 6 0 = q11EdgeS001G006082P02LogH6 := by
  have hBridge1 : q11EdgeS001G006082P02LogY = N3.frac (-102079543767) (2096943711785) := rfl
  have hInt2 : (2096943711785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2096943711785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4397172930394653147886225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-102079543767 : Int) * (-102079543767 : Int) * (4397172930394653147886225 : Int) = (10420233255678868550289 : Int) * 2096943711785 * 2096943711785 := rfl
  have hBridge6 : (q11EdgeS001G006082P02LogY * q11EdgeS001G006082P02LogY) = N3.frac (10420233255678868550289) (4397172930394653147886225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P02LogY ^ 2) = (q11EdgeS001G006082P02LogY * q11EdgeS001G006082P02LogY) := pow_two q11EdgeS001G006082P02LogY
  have hBridge8 : (q11EdgeS001G006082P02LogY ^ 2) = N3.frac (10420233255678868550289) (4397172930394653147886225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G006082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G006082P02LogH5_exact : hsum (q11EdgeS001G006082P02LogY ^ 2) 5 1 = q11EdgeS001G006082P02LogH5 := by
  have hBridge1 : q11EdgeS001G006082P02LogY = N3.frac (-102079543767) (2096943711785) := rfl
  have hInt2 : (2096943711785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2096943711785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4397172930394653147886225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-102079543767 : Int) * (-102079543767 : Int) * (4397172930394653147886225 : Int) = (10420233255678868550289 : Int) * 2096943711785 * 2096943711785 := rfl
  have hBridge6 : (q11EdgeS001G006082P02LogY * q11EdgeS001G006082P02LogY) = N3.frac (10420233255678868550289) (4397172930394653147886225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P02LogY ^ 2) = (q11EdgeS001G006082P02LogY * q11EdgeS001G006082P02LogY) := pow_two q11EdgeS001G006082P02LogY
  have hBridge8 : (q11EdgeS001G006082P02LogY ^ 2) = N3.frac (10420233255678868550289) (4397172930394653147886225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G006082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4397172930394653147886225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10420233255678868550289 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4397172930394653147886225 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G006082P02LogY ^ 2) * q11EdgeS001G006082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G006082P02LogY ^ 2) * q11EdgeS001G006082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G006082P02LogY ^ 2) * q11EdgeS001G006082P02LogH6)) = q11EdgeS001G006082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G006082P02LogY ^ 2) 5 0 q11EdgeS001G006082P02LogH6 q11EdgeS001G006082P02LogH5 q11EdgeS001G006082P02LogH6_exact hBridge32
theorem q11EdgeS001G006082P02LogH4_exact : hsum (q11EdgeS001G006082P02LogY ^ 2) 4 2 = q11EdgeS001G006082P02LogH4 := by
  have hBridge1 : q11EdgeS001G006082P02LogY = N3.frac (-102079543767) (2096943711785) := rfl
  have hInt2 : (2096943711785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2096943711785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4397172930394653147886225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-102079543767 : Int) * (-102079543767 : Int) * (4397172930394653147886225 : Int) = (10420233255678868550289 : Int) * 2096943711785 * 2096943711785 := rfl
  have hBridge6 : (q11EdgeS001G006082P02LogY * q11EdgeS001G006082P02LogY) = N3.frac (10420233255678868550289) (4397172930394653147886225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P02LogY ^ 2) = (q11EdgeS001G006082P02LogY * q11EdgeS001G006082P02LogY) := pow_two q11EdgeS001G006082P02LogY
  have hBridge8 : (q11EdgeS001G006082P02LogY ^ 2) = N3.frac (10420233255678868550289) (4397172930394653147886225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082P02LogH4 = N3.frac (48462684333642294443701076) (435320120109070661640736275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G006082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4397172930394653147886225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (48368902234341184626748475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10420233255678868550289 : Int) * (1 : Int) * (48368902234341184626748475 : Int) = (10420233255678868550289 : Int) * 4397172930394653147886225 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G006082P02LogY ^ 2) * q11EdgeS001G006082P02LogH5) = N3.frac (10420233255678868550289) (48368902234341184626748475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48368902234341184626748475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (435320120109070661640736275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 48368902234341184626748475 + (10420233255678868550289 : Int) * 9) * (435320120109070661640736275 : Int) = (48462684333642294443701076 : Int) * 9 * 48368902234341184626748475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G006082P02LogY ^ 2) * q11EdgeS001G006082P02LogH5)) = N3.frac (48462684333642294443701076) (435320120109070661640736275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (435320120109070661640736275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (435320120109070661640736275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (48462684333642294443701076 : Int) * 435320120109070661640736275 = (48462684333642294443701076 : Int) * 435320120109070661640736275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G006082P02LogY ^ 2) * q11EdgeS001G006082P02LogH5)) = q11EdgeS001G006082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G006082P02LogY ^ 2) 4 1 q11EdgeS001G006082P02LogH5 q11EdgeS001G006082P02LogH4 q11EdgeS001G006082P02LogH5_exact hBridge32
theorem q11EdgeS001G006082P02LogH3_exact : hsum (q11EdgeS001G006082P02LogY ^ 2) 3 3 = q11EdgeS001G006082P02LogH3 := by
  have hBridge1 : q11EdgeS001G006082P02LogY = N3.frac (-102079543767) (2096943711785) := rfl
  have hInt2 : (2096943711785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2096943711785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4397172930394653147886225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-102079543767 : Int) * (-102079543767 : Int) * (4397172930394653147886225 : Int) = (10420233255678868550289 : Int) * 2096943711785 * 2096943711785 := rfl
  have hBridge6 : (q11EdgeS001G006082P02LogY * q11EdgeS001G006082P02LogY) = N3.frac (10420233255678868550289) (4397172930394653147886225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P02LogY ^ 2) = (q11EdgeS001G006082P02LogY * q11EdgeS001G006082P02LogY) := pow_two q11EdgeS001G006082P02LogY
  have hBridge8 : (q11EdgeS001G006082P02LogY ^ 2) = N3.frac (10420233255678868550289) (4397172930394653147886225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082P02LogH3 = N3.frac (213079199502713869307971485442380851700301272909847) (1488804993044253590660180509892455506674286945798125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G006082P02LogH4 = N3.frac (48462684333642294443701076) (435320120109070661640736275) := rfl
  have hInt19 : (4397172930394653147886225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (435320120109070661640736275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (212686427577750512951454358556065072382040992256875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10420233255678868550289 : Int) * (48462684333642294443701076 : Int) * (212686427577750512951454358556065072382040992256875 : Int) = (56110274994765193788160983759397045465754378996 : Int) * 4397172930394653147886225 * 435320120109070661640736275 := rfl
  have hBridge23 : ((q11EdgeS001G006082P02LogY ^ 2) * q11EdgeS001G006082P02LogH4) = N3.frac (56110274994765193788160983759397045465754378996) (212686427577750512951454358556065072382040992256875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (212686427577750512951454358556065072382040992256875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1488804993044253590660180509892455506674286945798125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 212686427577750512951454358556065072382040992256875 + (56110274994765193788160983759397045465754378996 : Int) * 7) * (1488804993044253590660180509892455506674286945798125 : Int) = (213079199502713869307971485442380851700301272909847 : Int) * 7 * 212686427577750512951454358556065072382040992256875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G006082P02LogY ^ 2) * q11EdgeS001G006082P02LogH4)) = N3.frac (213079199502713869307971485442380851700301272909847) (1488804993044253590660180509892455506674286945798125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1488804993044253590660180509892455506674286945798125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1488804993044253590660180509892455506674286945798125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (213079199502713869307971485442380851700301272909847 : Int) * 1488804993044253590660180509892455506674286945798125 = (213079199502713869307971485442380851700301272909847 : Int) * 1488804993044253590660180509892455506674286945798125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G006082P02LogY ^ 2) * q11EdgeS001G006082P02LogH4)) = q11EdgeS001G006082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G006082P02LogY ^ 2) 3 2 q11EdgeS001G006082P02LogH4 q11EdgeS001G006082P02LogH3 q11EdgeS001G006082P02LogH4_exact hBridge32
theorem q11EdgeS001G006082P02LogH2_exact : hsum (q11EdgeS001G006082P02LogY ^ 2) 2 4 = q11EdgeS001G006082P02LogH2 := by
  have hBridge1 : q11EdgeS001G006082P02LogY = N3.frac (-102079543767) (2096943711785) := rfl
  have hInt2 : (2096943711785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2096943711785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4397172930394653147886225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-102079543767 : Int) * (-102079543767 : Int) * (4397172930394653147886225 : Int) = (10420233255678868550289 : Int) * 2096943711785 * 2096943711785 := rfl
  have hBridge6 : (q11EdgeS001G006082P02LogY * q11EdgeS001G006082P02LogY) = N3.frac (10420233255678868550289) (4397172930394653147886225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P02LogY ^ 2) = (q11EdgeS001G006082P02LogY * q11EdgeS001G006082P02LogY) := pow_two q11EdgeS001G006082P02LogY
  have hBridge8 : (q11EdgeS001G006082P02LogY ^ 2) = N3.frac (10420233255678868550289) (4397172930394653147886225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082P02LogH2 = N3.frac (1311526937770869962890953908642063971626766232526492559611990515479346461408) (6546533014050591757999890561793436249377549554761820723298918406489318328125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G006082P02LogH3 = N3.frac (213079199502713869307971485442380851700301272909847) (1488804993044253590660180509892455506674286945798125) := rfl
  have hInt19 : (4397172930394653147886225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1488804993044253590660180509892455506674286945798125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6546533014050591757999890561793436249377549554761820723298918406489318328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10420233255678868550289 : Int) * (213079199502713869307971485442380851700301272909847 : Int) * (6546533014050591757999890561793436249377549554761820723298918406489318328125 : Int) = (2220334960751611290975796283376721751256321574128414952206834181482795783 : Int) * 4397172930394653147886225 * 1488804993044253590660180509892455506674286945798125 := rfl
  have hBridge23 : ((q11EdgeS001G006082P02LogY ^ 2) * q11EdgeS001G006082P02LogH3) = N3.frac (2220334960751611290975796283376721751256321574128414952206834181482795783) (6546533014050591757999890561793436249377549554761820723298918406489318328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6546533014050591757999890561793436249377549554761820723298918406489318328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6546533014050591757999890561793436249377549554761820723298918406489318328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6546533014050591757999890561793436249377549554761820723298918406489318328125 + (2220334960751611290975796283376721751256321574128414952206834181482795783 : Int) * 5) * (6546533014050591757999890561793436249377549554761820723298918406489318328125 : Int) = (1311526937770869962890953908642063971626766232526492559611990515479346461408 : Int) * 5 * 6546533014050591757999890561793436249377549554761820723298918406489318328125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G006082P02LogY ^ 2) * q11EdgeS001G006082P02LogH3)) = N3.frac (1311526937770869962890953908642063971626766232526492559611990515479346461408) (6546533014050591757999890561793436249377549554761820723298918406489318328125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6546533014050591757999890561793436249377549554761820723298918406489318328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6546533014050591757999890561793436249377549554761820723298918406489318328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1311526937770869962890953908642063971626766232526492559611990515479346461408 : Int) * 6546533014050591757999890561793436249377549554761820723298918406489318328125 = (1311526937770869962890953908642063971626766232526492559611990515479346461408 : Int) * 6546533014050591757999890561793436249377549554761820723298918406489318328125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G006082P02LogY ^ 2) * q11EdgeS001G006082P02LogH3)) = q11EdgeS001G006082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G006082P02LogY ^ 2) 2 3 q11EdgeS001G006082P02LogH3 q11EdgeS001G006082P02LogH2 q11EdgeS001G006082P02LogH3_exact hBridge32
theorem q11EdgeS001G006082P02LogH1_exact : hsum (q11EdgeS001G006082P02LogY ^ 2) 1 5 = q11EdgeS001G006082P02LogH1 := by
  have hBridge1 : q11EdgeS001G006082P02LogY = N3.frac (-102079543767) (2096943711785) := rfl
  have hInt2 : (2096943711785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2096943711785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4397172930394653147886225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-102079543767 : Int) * (-102079543767 : Int) * (4397172930394653147886225 : Int) = (10420233255678868550289 : Int) * 2096943711785 * 2096943711785 := rfl
  have hBridge6 : (q11EdgeS001G006082P02LogY * q11EdgeS001G006082P02LogY) = N3.frac (10420233255678868550289) (4397172930394653147886225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P02LogY ^ 2) = (q11EdgeS001G006082P02LogY * q11EdgeS001G006082P02LogY) := pow_two q11EdgeS001G006082P02LogY
  have hBridge8 : (q11EdgeS001G006082P02LogY ^ 2) = N3.frac (10420233255678868550289) (4397172930394653147886225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082P02LogH1 = N3.frac (28827237007156217657939911443763894196033525131002265487621174428605712473436172213527957627854818861) (86358713271954544771483176588493485132133562534455036335128533660086287483720778963360917984152734375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G006082P02LogH2 = N3.frac (1311526937770869962890953908642063971626766232526492559611990515479346461408) (6546533014050591757999890561793436249377549554761820723298918406489318328125) := rfl
  have hInt19 : (4397172930394653147886225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6546533014050591757999890561793436249377549554761820723298918406489318328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (28786237757318181590494392196164495044044520844818345445042844553362095827906926321120305994717578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10420233255678868550289 : Int) * (1311526937770869962890953908642063971626766232526492559611990515479346461408 : Int) * (28786237757318181590494392196164495044044520844818345445042844553362095827906926321120305994717578125 : Int) = (13666416612678689148506415866466383996334762061306680859443291747872215176415297469217211045746912 : Int) * 4397172930394653147886225 * 6546533014050591757999890561793436249377549554761820723298918406489318328125 := rfl
  have hBridge23 : ((q11EdgeS001G006082P02LogY ^ 2) * q11EdgeS001G006082P02LogH2) = N3.frac (13666416612678689148506415866466383996334762061306680859443291747872215176415297469217211045746912) (28786237757318181590494392196164495044044520844818345445042844553362095827906926321120305994717578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (28786237757318181590494392196164495044044520844818345445042844553362095827906926321120305994717578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (86358713271954544771483176588493485132133562534455036335128533660086287483720778963360917984152734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 28786237757318181590494392196164495044044520844818345445042844553362095827906926321120305994717578125 + (13666416612678689148506415866466383996334762061306680859443291747872215176415297469217211045746912 : Int) * 3) * (86358713271954544771483176588493485132133562534455036335128533660086287483720778963360917984152734375 : Int) = (28827237007156217657939911443763894196033525131002265487621174428605712473436172213527957627854818861 : Int) * 3 * 28786237757318181590494392196164495044044520844818345445042844553362095827906926321120305994717578125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G006082P02LogY ^ 2) * q11EdgeS001G006082P02LogH2)) = N3.frac (28827237007156217657939911443763894196033525131002265487621174428605712473436172213527957627854818861) (86358713271954544771483176588493485132133562534455036335128533660086287483720778963360917984152734375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (86358713271954544771483176588493485132133562534455036335128533660086287483720778963360917984152734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (86358713271954544771483176588493485132133562534455036335128533660086287483720778963360917984152734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (28827237007156217657939911443763894196033525131002265487621174428605712473436172213527957627854818861 : Int) * 86358713271954544771483176588493485132133562534455036335128533660086287483720778963360917984152734375 = (28827237007156217657939911443763894196033525131002265487621174428605712473436172213527957627854818861 : Int) * 86358713271954544771483176588493485132133562534455036335128533660086287483720778963360917984152734375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G006082P02LogY ^ 2) * q11EdgeS001G006082P02LogH2)) = q11EdgeS001G006082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G006082P02LogY ^ 2) 1 4 q11EdgeS001G006082P02LogH2 q11EdgeS001G006082P02LogH1 q11EdgeS001G006082P02LogH2_exact hBridge32
theorem q11EdgeS001G006082P02LogH0_exact : hsum (q11EdgeS001G006082P02LogY ^ 2) 0 6 = q11EdgeS001G006082P02LogH0 := by
  have hBridge1 : q11EdgeS001G006082P02LogY = N3.frac (-102079543767) (2096943711785) := rfl
  have hInt2 : (2096943711785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2096943711785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4397172930394653147886225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-102079543767 : Int) * (-102079543767 : Int) * (4397172930394653147886225 : Int) = (10420233255678868550289 : Int) * 2096943711785 * 2096943711785 := rfl
  have hBridge6 : (q11EdgeS001G006082P02LogY * q11EdgeS001G006082P02LogY) = N3.frac (10420233255678868550289) (4397172930394653147886225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P02LogY ^ 2) = (q11EdgeS001G006082P02LogY * q11EdgeS001G006082P02LogY) := pow_two q11EdgeS001G006082P02LogY
  have hBridge8 : (q11EdgeS001G006082P02LogY ^ 2) = N3.frac (10420233255678868550289) (4397172930394653147886225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082P02LogH0 = N3.frac (126678194278961098765544935960802504015310147150989049571152271155628250258306942129962971251969259553948719094351571636895068) (126578065434383996833273212883263150080896176796499912738254212919160160607387530442037059064102934631763257013418195048828125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G006082P02LogH1 = N3.frac (28827237007156217657939911443763894196033525131002265487621174428605712473436172213527957627854818861) (86358713271954544771483176588493485132133562534455036335128533660086287483720778963360917984152734375) := rfl
  have hInt19 : (4397172930394653147886225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (86358713271954544771483176588493485132133562534455036335128533660086287483720778963360917984152734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (126578065434383996833273212883263150080896176796499912738254212919160160607387530442037059064102934631763257013418195048828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10420233255678868550289 : Int) * (28827237007156217657939911443763894196033525131002265487621174428605712473436172213527957627854818861 : Int) * (126578065434383996833273212883263150080896176796499912738254212919160160607387530442037059064102934631763257013418195048828125 : Int) = (100128844577101932271723077539353934413970354489136832898058236468089650919411687925912187866324922185462080933376588066943 : Int) * 4397172930394653147886225 * 86358713271954544771483176588493485132133562534455036335128533660086287483720778963360917984152734375 := rfl
  have hBridge23 : ((q11EdgeS001G006082P02LogY ^ 2) * q11EdgeS001G006082P02LogH1) = N3.frac (100128844577101932271723077539353934413970354489136832898058236468089650919411687925912187866324922185462080933376588066943) (126578065434383996833273212883263150080896176796499912738254212919160160607387530442037059064102934631763257013418195048828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (126578065434383996833273212883263150080896176796499912738254212919160160607387530442037059064102934631763257013418195048828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (126578065434383996833273212883263150080896176796499912738254212919160160607387530442037059064102934631763257013418195048828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 126578065434383996833273212883263150080896176796499912738254212919160160607387530442037059064102934631763257013418195048828125 + (100128844577101932271723077539353934413970354489136832898058236468089650919411687925912187866324922185462080933376588066943 : Int) * 1) * (126578065434383996833273212883263150080896176796499912738254212919160160607387530442037059064102934631763257013418195048828125 : Int) = (126678194278961098765544935960802504015310147150989049571152271155628250258306942129962971251969259553948719094351571636895068 : Int) * 1 * 126578065434383996833273212883263150080896176796499912738254212919160160607387530442037059064102934631763257013418195048828125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G006082P02LogY ^ 2) * q11EdgeS001G006082P02LogH1)) = N3.frac (126678194278961098765544935960802504015310147150989049571152271155628250258306942129962971251969259553948719094351571636895068) (126578065434383996833273212883263150080896176796499912738254212919160160607387530442037059064102934631763257013418195048828125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (126578065434383996833273212883263150080896176796499912738254212919160160607387530442037059064102934631763257013418195048828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (126578065434383996833273212883263150080896176796499912738254212919160160607387530442037059064102934631763257013418195048828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (126678194278961098765544935960802504015310147150989049571152271155628250258306942129962971251969259553948719094351571636895068 : Int) * 126578065434383996833273212883263150080896176796499912738254212919160160607387530442037059064102934631763257013418195048828125 = (126678194278961098765544935960802504015310147150989049571152271155628250258306942129962971251969259553948719094351571636895068 : Int) * 126578065434383996833273212883263150080896176796499912738254212919160160607387530442037059064102934631763257013418195048828125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G006082P02LogY ^ 2) * q11EdgeS001G006082P02LogH1)) = q11EdgeS001G006082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G006082P02LogY ^ 2) 0 5 q11EdgeS001G006082P02LogH1 q11EdgeS001G006082P02LogH0 q11EdgeS001G006082P02LogH1_exact hBridge32
theorem q11EdgeS001G006082P02LogP0_exact : (q11EdgeS001G006082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G006082P02LogP0 := by
  have hBridge1 : q11EdgeS001G006082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G006082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G006082P02LogP1_exact : (q11EdgeS001G006082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G006082P02LogP1 := by
  have hBridge1 : q11EdgeS001G006082P02LogP1 = N3.frac (10420233255678868550289) (4397172930394653147886225) := rfl
  have hBridge2 : q11EdgeS001G006082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G006082P02LogY = N3.frac (-102079543767) (2096943711785) := rfl
  have hInt4 : (2096943711785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2096943711785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4397172930394653147886225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-102079543767 : Int) * (-102079543767 : Int) * (4397172930394653147886225 : Int) = (10420233255678868550289 : Int) * 2096943711785 * 2096943711785 := rfl
  have hBridge8 : (q11EdgeS001G006082P02LogY * q11EdgeS001G006082P02LogY) = N3.frac (10420233255678868550289) (4397172930394653147886225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082P02LogY ^ 2) = (q11EdgeS001G006082P02LogY * q11EdgeS001G006082P02LogY) := pow_two q11EdgeS001G006082P02LogY
  have hBridge10 : (q11EdgeS001G006082P02LogY ^ 2) = N3.frac (10420233255678868550289) (4397172930394653147886225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4397172930394653147886225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4397172930394653147886225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (10420233255678868550289 : Int) * (4397172930394653147886225 : Int) = (10420233255678868550289 : Int) * 1 * 4397172930394653147886225 := rfl
  have hBridge15 : (q11EdgeS001G006082P02LogP0 * (q11EdgeS001G006082P02LogY ^ 2)) = N3.frac (10420233255678868550289) (4397172930394653147886225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4397172930394653147886225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4397172930394653147886225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10420233255678868550289 : Int) * 4397172930394653147886225 = (10420233255678868550289 : Int) * 4397172930394653147886225 := rfl
  have hBridge19 : (q11EdgeS001G006082P02LogP0 * (q11EdgeS001G006082P02LogY ^ 2)) = q11EdgeS001G006082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082P02LogY ^ 2) 0 q11EdgeS001G006082P02LogP0 q11EdgeS001G006082P02LogP1 q11EdgeS001G006082P02LogP0_exact hBridge19
theorem q11EdgeS001G006082P02LogP2_exact : (q11EdgeS001G006082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G006082P02LogP2 := by
  have hBridge1 : q11EdgeS001G006082P02LogP2 = N3.frac (108581261102755832312451017829961488521983521) (19335129779795501177404941686915006580185544750625) := rfl
  have hBridge2 : q11EdgeS001G006082P02LogP1 = N3.frac (10420233255678868550289) (4397172930394653147886225) := rfl
  have hBridge3 : q11EdgeS001G006082P02LogY = N3.frac (-102079543767) (2096943711785) := rfl
  have hInt4 : (2096943711785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2096943711785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4397172930394653147886225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-102079543767 : Int) * (-102079543767 : Int) * (4397172930394653147886225 : Int) = (10420233255678868550289 : Int) * 2096943711785 * 2096943711785 := rfl
  have hBridge8 : (q11EdgeS001G006082P02LogY * q11EdgeS001G006082P02LogY) = N3.frac (10420233255678868550289) (4397172930394653147886225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082P02LogY ^ 2) = (q11EdgeS001G006082P02LogY * q11EdgeS001G006082P02LogY) := pow_two q11EdgeS001G006082P02LogY
  have hBridge10 : (q11EdgeS001G006082P02LogY ^ 2) = N3.frac (10420233255678868550289) (4397172930394653147886225) := hBridge9.trans hBridge8
  have hInt11 : (4397172930394653147886225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4397172930394653147886225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (19335129779795501177404941686915006580185544750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10420233255678868550289 : Int) * (10420233255678868550289 : Int) * (19335129779795501177404941686915006580185544750625 : Int) = (108581261102755832312451017829961488521983521 : Int) * 4397172930394653147886225 * 4397172930394653147886225 := rfl
  have hBridge15 : (q11EdgeS001G006082P02LogP1 * (q11EdgeS001G006082P02LogY ^ 2)) = N3.frac (108581261102755832312451017829961488521983521) (19335129779795501177404941686915006580185544750625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19335129779795501177404941686915006580185544750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (19335129779795501177404941686915006580185544750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (108581261102755832312451017829961488521983521 : Int) * 19335129779795501177404941686915006580185544750625 = (108581261102755832312451017829961488521983521 : Int) * 19335129779795501177404941686915006580185544750625 := rfl
  have hBridge19 : (q11EdgeS001G006082P02LogP1 * (q11EdgeS001G006082P02LogY ^ 2)) = q11EdgeS001G006082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082P02LogY ^ 2) 1 q11EdgeS001G006082P02LogP1 q11EdgeS001G006082P02LogP2 q11EdgeS001G006082P02LogP1_exact hBridge19
theorem q11EdgeS001G006082P02LogP3_exact : (q11EdgeS001G006082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G006082P02LogP3 := by
  have hBridge1 : q11EdgeS001G006082P02LogP3 = N3.frac (1131442067886486699320784883895055843024621930507810321208017787569) (85019909273384308545453124179135535706201942269634035367518420863497640625) := rfl
  have hBridge2 : q11EdgeS001G006082P02LogP2 = N3.frac (108581261102755832312451017829961488521983521) (19335129779795501177404941686915006580185544750625) := rfl
  have hBridge3 : q11EdgeS001G006082P02LogY = N3.frac (-102079543767) (2096943711785) := rfl
  have hInt4 : (2096943711785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2096943711785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4397172930394653147886225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-102079543767 : Int) * (-102079543767 : Int) * (4397172930394653147886225 : Int) = (10420233255678868550289 : Int) * 2096943711785 * 2096943711785 := rfl
  have hBridge8 : (q11EdgeS001G006082P02LogY * q11EdgeS001G006082P02LogY) = N3.frac (10420233255678868550289) (4397172930394653147886225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082P02LogY ^ 2) = (q11EdgeS001G006082P02LogY * q11EdgeS001G006082P02LogY) := pow_two q11EdgeS001G006082P02LogY
  have hBridge10 : (q11EdgeS001G006082P02LogY ^ 2) = N3.frac (10420233255678868550289) (4397172930394653147886225) := hBridge9.trans hBridge8
  have hInt11 : (19335129779795501177404941686915006580185544750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4397172930394653147886225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (85019909273384308545453124179135535706201942269634035367518420863497640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (108581261102755832312451017829961488521983521 : Int) * (10420233255678868550289 : Int) * (85019909273384308545453124179135535706201942269634035367518420863497640625 : Int) = (1131442067886486699320784883895055843024621930507810321208017787569 : Int) * 19335129779795501177404941686915006580185544750625 * 4397172930394653147886225 := rfl
  have hBridge15 : (q11EdgeS001G006082P02LogP2 * (q11EdgeS001G006082P02LogY ^ 2)) = N3.frac (1131442067886486699320784883895055843024621930507810321208017787569) (85019909273384308545453124179135535706201942269634035367518420863497640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (85019909273384308545453124179135535706201942269634035367518420863497640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (85019909273384308545453124179135535706201942269634035367518420863497640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1131442067886486699320784883895055843024621930507810321208017787569 : Int) * 85019909273384308545453124179135535706201942269634035367518420863497640625 = (1131442067886486699320784883895055843024621930507810321208017787569 : Int) * 85019909273384308545453124179135535706201942269634035367518420863497640625 := rfl
  have hBridge19 : (q11EdgeS001G006082P02LogP2 * (q11EdgeS001G006082P02LogY ^ 2)) = q11EdgeS001G006082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082P02LogY ^ 2) 2 q11EdgeS001G006082P02LogP2 q11EdgeS001G006082P02LogP3 q11EdgeS001G006082P02LogP2_exact hBridge19
theorem q11EdgeS001G006082P02LogP4_exact : (q11EdgeS001G006082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G006082P02LogP4 := by
  have hBridge1 : q11EdgeS001G006082P02LogP4 = N3.frac (11789890262664836705739716107645956700662686967848607989180172417008297873745292195557441) (373847243601534825850576522028110325247331439543095395390166812381325919842947095079484493437890625) := rfl
  have hBridge2 : q11EdgeS001G006082P02LogP3 = N3.frac (1131442067886486699320784883895055843024621930507810321208017787569) (85019909273384308545453124179135535706201942269634035367518420863497640625) := rfl
  have hBridge3 : q11EdgeS001G006082P02LogY = N3.frac (-102079543767) (2096943711785) := rfl
  have hInt4 : (2096943711785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2096943711785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4397172930394653147886225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-102079543767 : Int) * (-102079543767 : Int) * (4397172930394653147886225 : Int) = (10420233255678868550289 : Int) * 2096943711785 * 2096943711785 := rfl
  have hBridge8 : (q11EdgeS001G006082P02LogY * q11EdgeS001G006082P02LogY) = N3.frac (10420233255678868550289) (4397172930394653147886225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082P02LogY ^ 2) = (q11EdgeS001G006082P02LogY * q11EdgeS001G006082P02LogY) := pow_two q11EdgeS001G006082P02LogY
  have hBridge10 : (q11EdgeS001G006082P02LogY ^ 2) = N3.frac (10420233255678868550289) (4397172930394653147886225) := hBridge9.trans hBridge8
  have hInt11 : (85019909273384308545453124179135535706201942269634035367518420863497640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4397172930394653147886225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (373847243601534825850576522028110325247331439543095395390166812381325919842947095079484493437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1131442067886486699320784883895055843024621930507810321208017787569 : Int) * (10420233255678868550289 : Int) * (373847243601534825850576522028110325247331439543095395390166812381325919842947095079484493437890625 : Int) = (11789890262664836705739716107645956700662686967848607989180172417008297873745292195557441 : Int) * 85019909273384308545453124179135535706201942269634035367518420863497640625 * 4397172930394653147886225 := rfl
  have hBridge15 : (q11EdgeS001G006082P02LogP3 * (q11EdgeS001G006082P02LogY ^ 2)) = N3.frac (11789890262664836705739716107645956700662686967848607989180172417008297873745292195557441) (373847243601534825850576522028110325247331439543095395390166812381325919842947095079484493437890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (373847243601534825850576522028110325247331439543095395390166812381325919842947095079484493437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (373847243601534825850576522028110325247331439543095395390166812381325919842947095079484493437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11789890262664836705739716107645956700662686967848607989180172417008297873745292195557441 : Int) * 373847243601534825850576522028110325247331439543095395390166812381325919842947095079484493437890625 = (11789890262664836705739716107645956700662686967848607989180172417008297873745292195557441 : Int) * 373847243601534825850576522028110325247331439543095395390166812381325919842947095079484493437890625 := rfl
  have hBridge19 : (q11EdgeS001G006082P02LogP3 * (q11EdgeS001G006082P02LogY ^ 2)) = q11EdgeS001G006082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082P02LogY ^ 2) 3 q11EdgeS001G006082P02LogP3 q11EdgeS001G006082P02LogP4 q11EdgeS001G006082P02LogP3_exact hBridge19
theorem q11EdgeS001G006082P02LogP5_exact : (q11EdgeS001G006082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G006082P02LogP5 := by
  have hBridge1 : q11EdgeS001G006082P02LogP5 = N3.frac (122853406595824602070975314275473993337903443773882524601772710465185000161303973479872557638537240857896650449) (1643870979667324634198353414068352598453197101253245619977327440508573514381656239506974793040297852360561779395041494140625) := rfl
  have hBridge2 : q11EdgeS001G006082P02LogP4 = N3.frac (11789890262664836705739716107645956700662686967848607989180172417008297873745292195557441) (373847243601534825850576522028110325247331439543095395390166812381325919842947095079484493437890625) := rfl
  have hBridge3 : q11EdgeS001G006082P02LogY = N3.frac (-102079543767) (2096943711785) := rfl
  have hInt4 : (2096943711785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2096943711785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4397172930394653147886225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-102079543767 : Int) * (-102079543767 : Int) * (4397172930394653147886225 : Int) = (10420233255678868550289 : Int) * 2096943711785 * 2096943711785 := rfl
  have hBridge8 : (q11EdgeS001G006082P02LogY * q11EdgeS001G006082P02LogY) = N3.frac (10420233255678868550289) (4397172930394653147886225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082P02LogY ^ 2) = (q11EdgeS001G006082P02LogY * q11EdgeS001G006082P02LogY) := pow_two q11EdgeS001G006082P02LogY
  have hBridge10 : (q11EdgeS001G006082P02LogY ^ 2) = N3.frac (10420233255678868550289) (4397172930394653147886225) := hBridge9.trans hBridge8
  have hInt11 : (373847243601534825850576522028110325247331439543095395390166812381325919842947095079484493437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4397172930394653147886225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1643870979667324634198353414068352598453197101253245619977327440508573514381656239506974793040297852360561779395041494140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11789890262664836705739716107645956700662686967848607989180172417008297873745292195557441 : Int) * (10420233255678868550289 : Int) * (1643870979667324634198353414068352598453197101253245619977327440508573514381656239506974793040297852360561779395041494140625 : Int) = (122853406595824602070975314275473993337903443773882524601772710465185000161303973479872557638537240857896650449 : Int) * 373847243601534825850576522028110325247331439543095395390166812381325919842947095079484493437890625 * 4397172930394653147886225 := rfl
  have hBridge15 : (q11EdgeS001G006082P02LogP4 * (q11EdgeS001G006082P02LogY ^ 2)) = N3.frac (122853406595824602070975314275473993337903443773882524601772710465185000161303973479872557638537240857896650449) (1643870979667324634198353414068352598453197101253245619977327440508573514381656239506974793040297852360561779395041494140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1643870979667324634198353414068352598453197101253245619977327440508573514381656239506974793040297852360561779395041494140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1643870979667324634198353414068352598453197101253245619977327440508573514381656239506974793040297852360561779395041494140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (122853406595824602070975314275473993337903443773882524601772710465185000161303973479872557638537240857896650449 : Int) * 1643870979667324634198353414068352598453197101253245619977327440508573514381656239506974793040297852360561779395041494140625 = (122853406595824602070975314275473993337903443773882524601772710465185000161303973479872557638537240857896650449 : Int) * 1643870979667324634198353414068352598453197101253245619977327440508573514381656239506974793040297852360561779395041494140625 := rfl
  have hBridge19 : (q11EdgeS001G006082P02LogP4 * (q11EdgeS001G006082P02LogY ^ 2)) = q11EdgeS001G006082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082P02LogY ^ 2) 4 q11EdgeS001G006082P02LogP4 q11EdgeS001G006082P02LogP5 q11EdgeS001G006082P02LogP4_exact hBridge19
theorem q11EdgeS001G006082P02LogP6_exact : (q11EdgeS001G006082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G006082P02LogP6 := by
  have hBridge1 : q11EdgeS001G006082P02LogP6 = N3.frac (1280161152983249176680891358265813654953767113037257538308183882138204075400982308484298757899126412467947776341518799243101610929761) (7228384972854499143863674121827119986636263346053148064590427064096660832964555333821947062925646746917094837162083283396321608083800364941650390625) := rfl
  have hBridge2 : q11EdgeS001G006082P02LogP5 = N3.frac (122853406595824602070975314275473993337903443773882524601772710465185000161303973479872557638537240857896650449) (1643870979667324634198353414068352598453197101253245619977327440508573514381656239506974793040297852360561779395041494140625) := rfl
  have hBridge3 : q11EdgeS001G006082P02LogY = N3.frac (-102079543767) (2096943711785) := rfl
  have hInt4 : (2096943711785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2096943711785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4397172930394653147886225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-102079543767 : Int) * (-102079543767 : Int) * (4397172930394653147886225 : Int) = (10420233255678868550289 : Int) * 2096943711785 * 2096943711785 := rfl
  have hBridge8 : (q11EdgeS001G006082P02LogY * q11EdgeS001G006082P02LogY) = N3.frac (10420233255678868550289) (4397172930394653147886225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082P02LogY ^ 2) = (q11EdgeS001G006082P02LogY * q11EdgeS001G006082P02LogY) := pow_two q11EdgeS001G006082P02LogY
  have hBridge10 : (q11EdgeS001G006082P02LogY ^ 2) = N3.frac (10420233255678868550289) (4397172930394653147886225) := hBridge9.trans hBridge8
  have hInt11 : (1643870979667324634198353414068352598453197101253245619977327440508573514381656239506974793040297852360561779395041494140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4397172930394653147886225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7228384972854499143863674121827119986636263346053148064590427064096660832964555333821947062925646746917094837162083283396321608083800364941650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (122853406595824602070975314275473993337903443773882524601772710465185000161303973479872557638537240857896650449 : Int) * (10420233255678868550289 : Int) * (7228384972854499143863674121827119986636263346053148064590427064096660832964555333821947062925646746917094837162083283396321608083800364941650390625 : Int) = (1280161152983249176680891358265813654953767113037257538308183882138204075400982308484298757899126412467947776341518799243101610929761 : Int) * 1643870979667324634198353414068352598453197101253245619977327440508573514381656239506974793040297852360561779395041494140625 * 4397172930394653147886225 := rfl
  have hBridge15 : (q11EdgeS001G006082P02LogP5 * (q11EdgeS001G006082P02LogY ^ 2)) = N3.frac (1280161152983249176680891358265813654953767113037257538308183882138204075400982308484298757899126412467947776341518799243101610929761) (7228384972854499143863674121827119986636263346053148064590427064096660832964555333821947062925646746917094837162083283396321608083800364941650390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7228384972854499143863674121827119986636263346053148064590427064096660832964555333821947062925646746917094837162083283396321608083800364941650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7228384972854499143863674121827119986636263346053148064590427064096660832964555333821947062925646746917094837162083283396321608083800364941650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1280161152983249176680891358265813654953767113037257538308183882138204075400982308484298757899126412467947776341518799243101610929761 : Int) * 7228384972854499143863674121827119986636263346053148064590427064096660832964555333821947062925646746917094837162083283396321608083800364941650390625 = (1280161152983249176680891358265813654953767113037257538308183882138204075400982308484298757899126412467947776341518799243101610929761 : Int) * 7228384972854499143863674121827119986636263346053148064590427064096660832964555333821947062925646746917094837162083283396321608083800364941650390625 := rfl
  have hBridge19 : (q11EdgeS001G006082P02LogP5 * (q11EdgeS001G006082P02LogY ^ 2)) = q11EdgeS001G006082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082P02LogY ^ 2) 5 q11EdgeS001G006082P02LogP5 q11EdgeS001G006082P02LogP6 q11EdgeS001G006082P02LogP5_exact hBridge19
def q11EdgeS001G006082P02LogPositive : QI := ⟨((1417113297521 : Rat) / 1099511627776), ((1417113297523 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G006082P02LogPositive_exact : logPos q11EdgeS001G006082P02LogArgument q11EdgeS001G006082P02LogK = q11EdgeS001G006082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G006082P02LogArgument q11EdgeS001G006082P02LogK q11EdgeS001G006082P02LogDown q11EdgeS001G006082P02LogUp q11EdgeS001G006082P02LogY q11EdgeS001G006082P02LogH0 q11EdgeS001G006082P02LogP6 q11EdgeS001G006082P02LogPositive
    q11EdgeS001G006082P02LogDown_exact q11EdgeS001G006082P02LogUp_exact q11EdgeS001G006082P02LogY_exact q11EdgeS001G006082P02LogH0_exact q11EdgeS001G006082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G006082P02LogDown = N3.frac (997432084009) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G006082P02LogUp = N3.frac (498716042005) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G006082P02LogY = N3.frac (-102079543767) (2096943711785) := rfl
  have hBridge7 : q11EdgeS001G006082P02LogH0 = N3.frac (126678194278961098765544935960802504015310147150989049571152271155628250258306942129962971251969259553948719094351571636895068) (126578065434383996833273212883263150080896176796499912738254212919160160607387530442037059064102934631763257013418195048828125) := rfl
  have hBridge8 : q11EdgeS001G006082P02LogP6 = N3.frac (1280161152983249176680891358265813654953767113037257538308183882138204075400982308484298757899126412467947776341518799243101610929761) (7228384972854499143863674121827119986636263346053148064590427064096660832964555333821947062925646746917094837162083283396321608083800364941650390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (997432084009 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 997432084008 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G006082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2096943711785 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2096943711784 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-102079543767 : Int) * 1 < (0 : Int) * 2096943711785 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 102079543766 rfl
  have hBridge16 : q11EdgeS001G006082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G006082P02LogY) = N3.frac (102079543767) (2096943711785) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-102079543767) (2096943711785))
  have hInt18 : (2096943711785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (126578065434383996833273212883263150080896176796499912738254212919160160607387530442037059064102934631763257013418195048828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (265427078362541786684567616814442311833545951990868117613783392399617407328951948177049872430405285998040866321098083476144757752001953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-102079543767 : Int) * (126678194278961098765544935960802504015310147150989049571152271155628250258306942129962971251969259553948719094351571636895068 : Int) * (265427078362541786684567616814442311833545951990868117613783392399617407328951948177049872430405285998040866321098083476144757752001953125 : Int) = (-12931252277223738488727853962015951405074045404178597043036170844052405640624472554475491326004758815575891168465449859393665925892441156 : Int) * 2096943711785 * 126578065434383996833273212883263150080896176796499912738254212919160160607387530442037059064102934631763257013418195048828125 := rfl
  have hBridge22 : (q11EdgeS001G006082P02LogY * q11EdgeS001G006082P02LogH0) = N3.frac (-12931252277223738488727853962015951405074045404178597043036170844052405640624472554475491326004758815575891168465449859393665925892441156) (265427078362541786684567616814442311833545951990868117613783392399617407328951948177049872430405285998040866321098083476144757752001953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (265427078362541786684567616814442311833545951990868117613783392399617407328951948177049872430405285998040866321098083476144757752001953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (265427078362541786684567616814442311833545951990868117613783392399617407328951948177049872430405285998040866321098083476144757752001953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-12931252277223738488727853962015951405074045404178597043036170844052405640624472554475491326004758815575891168465449859393665925892441156 : Int) * (265427078362541786684567616814442311833545951990868117613783392399617407328951948177049872430405285998040866321098083476144757752001953125 : Int) = (-25862504554447476977455707924031902810148090808357194086072341688104811281248945108950982652009517631151782336930899718787331851784882312 : Int) * 1 * 265427078362541786684567616814442311833545951990868117613783392399617407328951948177049872430405285998040866321098083476144757752001953125 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G006082P02LogY * q11EdgeS001G006082P02LogH0)) = N3.frac (-25862504554447476977455707924031902810148090808357194086072341688104811281248945108950982652009517631151782336930899718787331851784882312) (265427078362541786684567616814442311833545951990868117613783392399617407328951948177049872430405285998040866321098083476144757752001953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2096943711785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (7228384972854499143863674121827119986636263346053148064590427064096660832964555333821947062925646746917094837162083283396321608083800364941650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15157516415188429901470597519051811270853605657555432232446439053565172075100924547046613424427084650952043353507519075948382694070844398589681955060982666015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (102079543767 : Int) * (1280161152983249176680891358265813654953767113037257538308183882138204075400982308484298757899126412467947776341518799243101610929761 : Int) * (15157516415188429901470597519051811270853605657555432232446439053565172075100924547046613424427084650952043353507519075948382694070844398589681955060982666015625 : Int) = (130678266444766766948863765198667202210719306376811967183380935731010772457672341633715670489267611592587569519724395406589477365732743562349687 : Int) * 2096943711785 * 7228384972854499143863674121827119986636263346053148064590427064096660832964555333821947062925646746917094837162083283396321608083800364941650390625 := rfl
  have hBridge32 : ((-q11EdgeS001G006082P02LogY) * q11EdgeS001G006082P02LogP6) = N3.frac (130678266444766766948863765198667202210719306376811967183380935731010772457672341633715670489267611592587569519724395406589477365732743562349687) (15157516415188429901470597519051811270853605657555432232446439053565172075100924547046613424427084650952043353507519075948382694070844398589681955060982666015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2096943711785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2096943711785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4397172930394653147886225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-102079543767 : Int) * (-102079543767 : Int) * (4397172930394653147886225 : Int) = (10420233255678868550289 : Int) * 2096943711785 * 2096943711785 := rfl
  have hBridge37 : (q11EdgeS001G006082P02LogY * q11EdgeS001G006082P02LogY) = N3.frac (10420233255678868550289) (4397172930394653147886225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G006082P02LogY ^ 2) = (q11EdgeS001G006082P02LogY * q11EdgeS001G006082P02LogY) := pow_two q11EdgeS001G006082P02LogY
  have hBridge39 : (q11EdgeS001G006082P02LogY ^ 2) = N3.frac (10420233255678868550289) (4397172930394653147886225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4397172930394653147886225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4397172930394653147886225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4397172930394653147886225 - (10420233255678868550289 : Int) * 1) * (4397172930394653147886225 : Int) = (4386752697138974279335936 : Int) * 1 * 4397172930394653147886225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G006082P02LogY ^ 2)) = N3.frac (4386752697138974279335936) (4397172930394653147886225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (15157516415188429901470597519051811270853605657555432232446439053565172075100924547046613424427084650952043353507519075948382694070844398589681955060982666015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4397172930394653147886225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (15121596777929844979810427762964620553401623687866362902246637729094778996727823008021117500773974093322403705122605722818922030374411197392436697497600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4386752697138974279335936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (130678266444766766948863765198667202210719306376811967183380935731010772457672341633715670489267611592587569519724395406589477365732743562349687 : Int) * 4397172930394653147886225 * (15121596777929844979810427762964620553401623687866362902246637729094778996727823008021117500773974093322403705122605722818922030374411197392436697497600000000000 : Int) = (130678266444766766948863765198667202210719306376811967183380935731010772457672341633715670489267611592587569519724395406589477365732743562349687 : Int) * 15157516415188429901470597519051811270853605657555432232446439053565172075100924547046613424427084650952043353507519075948382694070844398589681955060982666015625 * (4386752697138974279335936 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G006082P02LogY) * q11EdgeS001G006082P02LogP6) / ((1 : Rat) - (q11EdgeS001G006082P02LogY ^ 2))) = N3.frac (130678266444766766948863765198667202210719306376811967183380935731010772457672341633715670489267611592587569519724395406589477365732743562349687) (15121596777929844979810427762964620553401623687866362902246637729094778996727823008021117500773974093322403705122605722818922030374411197392436697497600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (15121596777929844979810427762964620553401623687866362902246637729094778996727823008021117500773974093322403705122605722818922030374411197392436697497600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (7560798388964922489905213881482310276700811843933181451123318864547389498363911504010558750386987046661201852561302861409461015187205598696218348748800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (130678266444766766948863765198667202210719306376811967183380935731010772457672341633715670489267611592587569519724395406589477365732743562349687 : Int) * (7560798388964922489905213881482310276700811843933181451123318864547389498363911504010558750386987046661201852561302861409461015187205598696218348748800000000000 : Int) = (130678266444766766948863765198667202210719306376811967183380935731010772457672341633715670489267611592587569519724395406589477365732743562349687 : Int) * 1 * 15121596777929844979810427762964620553401623687866362902246637729094778996727823008021117500773974093322403705122605722818922030374411197392436697497600000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G006082P02LogY) * q11EdgeS001G006082P02LogP6) / ((1 : Rat) - (q11EdgeS001G006082P02LogY ^ 2)))) = N3.frac (130678266444766766948863765198667202210719306376811967183380935731010772457672341633715670489267611592587569519724395406589477365732743562349687) (7560798388964922489905213881482310276700811843933181451123318864547389498363911504010558750386987046661201852561302861409461015187205598696218348748800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS001G006082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G006082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G006082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G006082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((498716042005 : Int) * 1099511627776 - (997432084009 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G006082P02LogUp - q11EdgeS001G006082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (997432084009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (997432084009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (997432084009 : Int) = (1 : Int) * 1099511627776 * (997432084009 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G006082P02LogUp - q11EdgeS001G006082P02LogDown) / q11EdgeS001G006082P02LogDown) = N3.frac (1) (997432084009) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (265427078362541786684567616814442311833545951990868117613783392399617407328951948177049872430405285998040866321098083476144757752001953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (7560798388964922489905213881482310276700811843933181451123318864547389498363911504010558750386987046661201852561302861409461015187205598696218348748800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (116436295190059806344540293774827578261192502396570994347299110514029798274804237161762604755959600518582508529444064065705699633882966219921762570731520000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-25862504554447476977455707924031902810148090808357194086072341688104811281248945108950982652009517631151782336930899718787331851784882312 : Int) * 7560798388964922489905213881482310276700811843933181451123318864547389498363911504010558750386987046661201852561302861409461015187205598696218348748800000000000 - (130678266444766766948863765198667202210719306376811967183380935731010772457672341633715670489267611592587569519724395406589477365732743562349687 : Int) * 265427078362541786684567616814442311833545951990868117613783392399617407328951948177049872430405285998040866321098083476144757752001953125) * (116436295190059806344540293774827578261192502396570994347299110514029798274804237161762604755959600518582508529444064065705699633882966219921762570731520000000000 : Int) = (-11345241160899149603242896811418720478055433808091695785295135432281350992780374526233245671964826041486247565221334850729108762018722028713918978221376787421583 : Int) * 265427078362541786684567616814442311833545951990868117613783392399617407328951948177049872430405285998040866321098083476144757752001953125 * 7560798388964922489905213881482310276700811843933181451123318864547389498363911504010558750386987046661201852561302861409461015187205598696218348748800000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G006082P02LogY * q11EdgeS001G006082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G006082P02LogY) * q11EdgeS001G006082P02LogP6) / ((1 : Rat) - (q11EdgeS001G006082P02LogY ^ 2))))) = N3.frac (-11345241160899149603242896811418720478055433808091695785295135432281350992780374526233245671964826041486247565221334850729108762018722028713918978221376787421583) (116436295190059806344540293774827578261192502396570994347299110514029798274804237161762604755959600518582508529444064065705699633882966219921762570731520000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G006082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (116436295190059806344540293774827578261192502396570994347299110514029798274804237161762604755959600518582508529444064065705699633882966219921762570731520000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (5685365976077138981667006531974002844784790156082568083364214380567861243886925642664189685349589869071411549289260940708286114935691709957117313024000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-11345241160899149603242896811418720478055433808091695785295135432281350992780374526233245671964826041486247565221334850729108762018722028713918978221376787421583 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 116436295190059806344540293774827578261192502396570994347299110514029798274804237161762604755959600518582508529444064065705699633882966219921762570731520000000000) * (5685365976077138981667006531974002844784790156082568083364214380567861243886925642664189685349589869071411549289260940708286114935691709957117313024000000000000000000000 : Int) = (7327623939979091927247065596387953625519245781696171592463594806911444141483059383999382993428846081427202528225471576785379310391523288180872186972779828476863165472141 : Int) * 116436295190059806344540293774827578261192502396570994347299110514029798274804237161762604755959600518582508529444064065705699633882966219921762570731520000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G006082P02LogY * q11EdgeS001G006082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G006082P02LogY) * q11EdgeS001G006082P02LogP6) / ((1 : Rat) - (q11EdgeS001G006082P02LogY ^ 2))))) + ((q11EdgeS001G006082P02LogK : Rat) * L2.lo)) = N3.frac (7327623939979091927247065596387953625519245781696171592463594806911444141483059383999382993428846081427202528225471576785379310391523288180872186972779828476863165472141) (5685365976077138981667006531974002844784790156082568083364214380567861243886925642664189685349589869071411549289260940708286114935691709957117313024000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (265427078362541786684567616814442311833545951990868117613783392399617407328951948177049872430405285998040866321098083476144757752001953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7560798388964922489905213881482310276700811843933181451123318864547389498363911504010558750386987046661201852561302861409461015187205598696218348748800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (582181475950299031722701468874137891305962511982854971736495552570148991374021185808813023779798002592912542647220320328528498169414831099608812853657600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-25862504554447476977455707924031902810148090808357194086072341688104811281248945108950982652009517631151782336930899718787331851784882312 : Int) * 7560798388964922489905213881482310276700811843933181451123318864547389498363911504010558750386987046661201852561302861409461015187205598696218348748800000000000 + (130678266444766766948863765198667202210719306376811967183380935731010772457672341633715670489267611592587569519724395406589477365732743562349687 : Int) * 265427078362541786684567616814442311833545951990868117613783392399617407328951948177049872430405285998040866321098083476144757752001953125) * (582181475950299031722701468874137891305962511982854971736495552570148991374021185808813023779798002592912542647220320328528498169414831099608812853657600000000000 : Int) = (-56726205804495727891761451563011492265257328445709338475702495132363808723237770055507269878283518615217982478894488995159837772536717528790080568264375335256117 : Int) * 265427078362541786684567616814442311833545951990868117613783392399617407328951948177049872430405285998040866321098083476144757752001953125 * 7560798388964922489905213881482310276700811843933181451123318864547389498363911504010558750386987046661201852561302861409461015187205598696218348748800000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G006082P02LogY * q11EdgeS001G006082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G006082P02LogY) * q11EdgeS001G006082P02LogP6) / ((1 : Rat) - (q11EdgeS001G006082P02LogY ^ 2))))) = N3.frac (-56726205804495727891761451563011492265257328445709338475702495132363808723237770055507269878283518615217982478894488995159837772536717528790080568264375335256117) (582181475950299031722701468874137891305962511982854971736495552570148991374021185808813023779798002592912542647220320328528498169414831099608812853657600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (582181475950299031722701468874137891305962511982854971736495552570148991374021185808813023779798002592912542647220320328528498169414831099608812853657600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (997432084009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (582181475950299031722701468874137891305962511982854971736495552570148991374021185808813023779798002592912542647220320328528498169414831099608812853657600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-56726205804495727891761451563011492265257328445709338475702495132363808723237770055507269878283518615217982478894488995159837772536717528790080568264375335256117 : Int) * 997432084009 + (1 : Int) * 582181475950299031722701468874137891305962511982854971736495552570148991374021185808813023779798002592912542647220320328528498169414831099608812853657600000000000) * (582181475950299031722701468874137891305962511982854971736495552570148991374021185808813023779798002592912542647220320328528498169414831099608812853657600000000000 : Int) = (-56726205803912047573788999105926755660012559457649837082031345228594064733895412691083508300619049613055006356328287527808478231627497826668254844257975335256117 : Int) * 582181475950299031722701468874137891305962511982854971736495552570148991374021185808813023779798002592912542647220320328528498169414831099608812853657600000000000 * 997432084009 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G006082P02LogY * q11EdgeS001G006082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G006082P02LogY) * q11EdgeS001G006082P02LogP6) / ((1 : Rat) - (q11EdgeS001G006082P02LogY ^ 2))))) + ((q11EdgeS001G006082P02LogUp - q11EdgeS001G006082P02LogDown) / q11EdgeS001G006082P02LogDown)) = N3.frac (-56726205803912047573788999105926755660012559457649837082031345228594064733895412691083508300619049613055006356328287527808478231627497826668254844257975335256117) (582181475950299031722701468874137891305962511982854971736495552570148991374021185808813023779798002592912542647220320328528498169414831099608812853657600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G006082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (582181475950299031722701468874137891305962511982854971736495552570148991374021185808813023779798002592912542647220320328528498169414831099608812853657600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (5685365976077138981667006531974002844784790156082568083364214380567861243886925642664189685349589869071411549289260940708286114935691709957117313024000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-56726205803912047573788999105926755660012559457649837082031345228594064733895412691083508300619049613055006356328287527808478231627497826668254844257975335256117 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 582181475950299031722701468874137891305962511982854971736495552570148991374021185808813023779798002592912542647220320328528498169414831099608812853657600000000000) * (5685365976077138981667006531974002844784790156082568083364214380567861243886925642664189685349589869071411549289260940708286114935691709957117313024000000000000000000000 : Int) = (7327623939984792126891497704816346641082820122717235241165316066254983205677194648112889028994794547891986293043225314393024727029809938157028408097660084961736364941939 : Int) * 582181475950299031722701468874137891305962511982854971736495552570148991374021185808813023779798002592912542647220320328528498169414831099608812853657600000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G006082P02LogY * q11EdgeS001G006082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G006082P02LogY) * q11EdgeS001G006082P02LogP6) / ((1 : Rat) - (q11EdgeS001G006082P02LogY ^ 2))))) + ((q11EdgeS001G006082P02LogUp - q11EdgeS001G006082P02LogDown) / q11EdgeS001G006082P02LogDown)) + ((q11EdgeS001G006082P02LogK : Rat) * L2.hi)) = N3.frac (7327623939984792126891497704816346641082820122717235241165316066254983205677194648112889028994794547891986293043225314393024727029809938157028408097660084961736364941939) (5685365976077138981667006531974002844784790156082568083364214380567861243886925642664189685349589869071411549289260940708286114935691709957117313024000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (5685365976077138981667006531974002844784790156082568083364214380567861243886925642664189685349589869071411549289260940708286114935691709957117313024000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1417113297521 : Int) * 5685365976077138981667006531974002844784790156082568083364214380567861243886925642664189685349589869071411549289260940708286114935691709957117313024000000000000000000000 ≤ (7327623939979091927247065596387953625519245781696171592463594806911444141483059383999382993428846081427202528225471576785379310391523288180872186972779828476863165472141 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4424666160218468309241623973457946976390841734806556073612091245959469294851475417409343598659822211822842576367977301320034505569095242966370798749897822689790489788416 rfl
  have hInt115 : (7327623939979091927247065596387953625519245781696171592463594806911444141483059383999382993428846081427202528225471576785379310391523288180872186972779828476863165472141 : Int) * 1099511627776 < ((1417113297521 : Int)+1) * 5685365976077138981667006531974002844784790156082568083364214380567861243886925642664189685349589869071411549289260940708286114935691709957117313024000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1260699815858670672425382558516055868393948421276012009752123134608391949035450225254846086689767657248568972921283639388251609366596466990746514274102177310209510211583 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G006082P02LogY * q11EdgeS001G006082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G006082P02LogY) * q11EdgeS001G006082P02LogP6) / ((1 : Rat) - (q11EdgeS001G006082P02LogY ^ 2))))) + ((q11EdgeS001G006082P02LogK : Rat) * L2.lo))) = N3.frac (1417113297521) 1099511627776 := root129_rdn_cert (1417113297521 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (5685365976077138981667006531974002844784790156082568083364214380567861243886925642664189685349589869071411549289260940708286114935691709957117313024000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1417113297523 : Int)-1) * 5685365976077138981667006531974002844784790156082568083364214380567861243886925642664189685349589869071411549289260940708286114935691709957117313024000000000000000000000 < (7327623939984792126891497704816346641082820122717235241165316066254983205677194648112889028994794547891986293043225314393024727029809938157028408097660084961736364941939 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5006735973839053280796751119658869840462273865655358944087162526129029969129248566261701673335577777377403047968916431200016709606881809695342066493209292684529619697663 rfl
  have hInt119 : (7327623939984792126891497704816346641082820122717235241165316066254983205677194648112889028994794547891986293043225314393024727029809938157028408097660084961736364941939 : Int) * 1099511627776 ≤ (1417113297523 : Int) * 5685365976077138981667006531974002844784790156082568083364214380567861243886925642664189685349589869071411549289260940708286114935691709957117313024000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 678630002238085700870255412315133004322516290427209139277051854438831274757677076402488012014012091694008501320344509508269405328809900261775246530790707315470380302336 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G006082P02LogY * q11EdgeS001G006082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G006082P02LogY) * q11EdgeS001G006082P02LogP6) / ((1 : Rat) - (q11EdgeS001G006082P02LogY ^ 2))))) + ((q11EdgeS001G006082P02LogUp - q11EdgeS001G006082P02LogDown) / q11EdgeS001G006082P02LogDown)) + ((q11EdgeS001G006082P02LogK : Rat) * L2.hi))) = N3.frac (1417113297523) 1099511627776 := root129_rup_cert (1417113297523 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G006082P02LogPositive.lo = N3.frac (1417113297521) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G006082P02LogPositive.hi = N3.frac (1417113297523) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1417113297521 : Int) * 1099511627776 = (1417113297521 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G006082P02LogY * q11EdgeS001G006082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G006082P02LogY) * q11EdgeS001G006082P02LogP6) / ((1 : Rat) - (q11EdgeS001G006082P02LogY ^ 2))))) + ((q11EdgeS001G006082P02LogK : Rat) * L2.lo))) = q11EdgeS001G006082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1417113297523 : Int) * 1099511627776 = (1417113297523 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G006082P02LogY * q11EdgeS001G006082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G006082P02LogY) * q11EdgeS001G006082P02LogP6) / ((1 : Rat) - (q11EdgeS001G006082P02LogY ^ 2))))) + ((q11EdgeS001G006082P02LogUp - q11EdgeS001G006082P02LogDown) / q11EdgeS001G006082P02LogDown)) + ((q11EdgeS001G006082P02LogK : Rat) * L2.hi))) = q11EdgeS001G006082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G006082P02LogValue : QI := ⟨((1417113297521 : Rat) / 1099511627776), ((1417113297523 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G006082P02LogValue_exact : logI q11EdgeS001G006082P02LogArgument = q11EdgeS001G006082P02LogValue := by
  refine q11LogI082_exact q11EdgeS001G006082P02LogArgument q11EdgeS001G006082P02LogK q11EdgeS001G006082P02LogPositive q11EdgeS001G006082P02LogValue q11EdgeS001G006082P02LogK_exact q11EdgeS001G006082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G006082P02LogArgument = N3.frac (90947043025561476218389343371560192722002121) (25063694290973776644765473509653828025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25063694290973776644765473509653828025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25063694290973776644765473509653828024999999 rfl
  have hInt7 : (0 : Int) * 25063694290973776644765473509653828025000000 < (90947043025561476218389343371560192722002121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 90947043025561476218389343371560192722002120 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G006082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G006082P02LogPositive.lo = N3.frac (1417113297521) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G006082P02LogPositive.hi = N3.frac (1417113297523) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G006082P02LogValue.lo = N3.frac (1417113297521) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G006082P02LogValue.hi = N3.frac (1417113297523) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1417113297521 : Int) * 1099511627776 = (1417113297521 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G006082P02LogPositive.lo = q11EdgeS001G006082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1417113297523 : Int) * 1099511627776 = (1417113297523 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G006082P02LogPositive.hi = q11EdgeS001G006082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G006082P02AtanMagnitude : Rat := ((9527861231683072247261 : Rat) / 408538095350000000000)
def q11EdgeS001G006082P02AtanReduced : Rat := ((408538095350000000000 : Rat) / 9527861231683072247261)
def q11EdgeS001G006082P02AtanRatio : Rat := ((408538095350000000000 : Rat) / 9527861231683072247261)
def q11EdgeS001G006082P02AtanDown : Rat := ((47145143627 : Rat) / 1099511627776)
def q11EdgeS001G006082P02AtanUp : Rat := ((11786285907 : Rat) / 274877906944)
def q11EdgeS001G006082P02AtanIndex : Nat := 0
theorem q11EdgeS001G006082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G006082P02AtanArgument = q11EdgeS001G006082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS001G006082P02AtanArgument = N3.frac (9527861231683072247261) (408538095350000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (408538095350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 408538095349999999999 rfl
  have hInt5 : (0 : Int) * 408538095350000000000 ≤ (9527861231683072247261 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9527861231683072247261 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G006082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G006082P02AtanMagnitude = N3.frac (9527861231683072247261) (408538095350000000000) := rfl
  have hInt8 : (408538095350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (408538095350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9527861231683072247261 : Int) * 408538095350000000000 = (9527861231683072247261 : Int) * 408538095350000000000 := rfl
  have hBridge11 : q11EdgeS001G006082P02AtanArgument = q11EdgeS001G006082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G006082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS001G006082P02AtanMagnitude = q11EdgeS001G006082P02AtanReduced := by
  have hBridge1 : q11EdgeS001G006082P02AtanMagnitude = N3.frac (9527861231683072247261) (408538095350000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (408538095350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 408538095349999999999 rfl
  have hInt5 : (1 : Int) * 408538095350000000000 < (9527861231683072247261 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9119323136333072247260 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G006082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (408538095350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9527861231683072247261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9527861231683072247261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 408538095350000000000 * (9527861231683072247261 : Int) = (408538095350000000000 : Int) * 1 * (9527861231683072247261 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G006082P02AtanMagnitude) = N3.frac (408538095350000000000) (9527861231683072247261) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G006082P02AtanReduced = N3.frac (408538095350000000000) (9527861231683072247261) := rfl
  have hInt14 : (9527861231683072247261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9527861231683072247261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (408538095350000000000 : Int) * 9527861231683072247261 = (408538095350000000000 : Int) * 9527861231683072247261 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G006082P02AtanMagnitude) = q11EdgeS001G006082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G006082P02AtanIndex_exact : atIdx q11EdgeS001G006082P02AtanReduced = q11EdgeS001G006082P02AtanIndex := by
  have hBridge1 : q11EdgeS001G006082P02AtanReduced = N3.frac (408538095350000000000) (9527861231683072247261) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (9527861231683072247261 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9527861231683072247260 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (408538095350000000000 : Int) * 8 < (1 : Int) * 9527861231683072247261 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6259556468883072247260 rfl
  have hBridge13 : q11EdgeS001G006082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G006082P02AtanIndex]
theorem q11EdgeS001G006082P02AtanRatio_exact : (q11EdgeS001G006082P02AtanReduced - (q11EdgeS001G006082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS001G006082P02AtanReduced * ((q11EdgeS001G006082P02AtanIndex : Rat) / 4)) = q11EdgeS001G006082P02AtanRatio := by
  have hBridge1 : q11EdgeS001G006082P02AtanReduced = N3.frac (408538095350000000000) (9527861231683072247261) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G006082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G006082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G006082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G006082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (9527861231683072247261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9527861231683072247261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((408538095350000000000 : Int) * 1 - (0 : Int) * 9527861231683072247261) * (9527861231683072247261 : Int) = (408538095350000000000 : Int) * 9527861231683072247261 * 1 := rfl
  have hBridge16 : (q11EdgeS001G006082P02AtanReduced - ((q11EdgeS001G006082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (408538095350000000000) (9527861231683072247261) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (9527861231683072247261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (408538095350000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 9527861231683072247261 * 1 := rfl
  have hBridge22 : (q11EdgeS001G006082P02AtanReduced * ((q11EdgeS001G006082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G006082P02AtanReduced * ((q11EdgeS001G006082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (9527861231683072247261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9527861231683072247261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (408538095350000000000 : Int) * 1 * (9527861231683072247261 : Int) = (408538095350000000000 : Int) * 9527861231683072247261 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G006082P02AtanReduced - ((q11EdgeS001G006082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G006082P02AtanReduced * ((q11EdgeS001G006082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (408538095350000000000) (9527861231683072247261) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G006082P02AtanRatio = N3.frac (408538095350000000000) (9527861231683072247261) := rfl
  have hInt35 : (9527861231683072247261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (9527861231683072247261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (408538095350000000000 : Int) * 9527861231683072247261 = (408538095350000000000 : Int) * 9527861231683072247261 := rfl
  have hBridge38 : ((q11EdgeS001G006082P02AtanReduced - ((q11EdgeS001G006082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G006082P02AtanReduced * ((q11EdgeS001G006082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G006082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G006082P02AtanDown_exact : rdn q11EdgeS001G006082P02AtanRatio = q11EdgeS001G006082P02AtanDown := by
  have hBridge1 : q11EdgeS001G006082P02AtanRatio = N3.frac (408538095350000000000) (9527861231683072247261) := rfl
  have hInt2 : 0 < (9527861231683072247261 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (47145143627 : Int) * 9527861231683072247261 ≤ (408538095350000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 961632399862497644353 rfl
  have hInt4 : (408538095350000000000 : Int) * 1099511627776 < ((47145143627 : Int)+1) * 9527861231683072247261 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8566228831820574602907 rfl
  have hBridge5 : (rdn q11EdgeS001G006082P02AtanRatio) = N3.frac (47145143627) 1099511627776 := root129_rdn_cert (47145143627 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G006082P02AtanDown = N3.frac (47145143627) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (47145143627 : Int) * 1099511627776 = (47145143627 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G006082P02AtanRatio) = q11EdgeS001G006082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G006082P02AtanUp_exact : rup q11EdgeS001G006082P02AtanRatio = q11EdgeS001G006082P02AtanUp := by
  have hBridge1 : q11EdgeS001G006082P02AtanRatio = N3.frac (408538095350000000000) (9527861231683072247261) := rfl
  have hInt2 : 0 < (9527861231683072247261 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((47145143628 : Int)-1) * 9527861231683072247261 < (408538095350000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 961632399862497644352 rfl
  have hInt4 : (408538095350000000000 : Int) * 1099511627776 ≤ (47145143628 : Int) * 9527861231683072247261 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8566228831820574602908 rfl
  have hBridge5 : (rup q11EdgeS001G006082P02AtanRatio) = N3.frac (47145143628) 1099511627776 := root129_rup_cert (47145143628 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G006082P02AtanUp = N3.frac (11786285907) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (47145143628 : Int) * 274877906944 = (11786285907 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G006082P02AtanRatio) = q11EdgeS001G006082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G006082P02AtanH0 : Rat := ((8942018410569072631567160408889185738055554797983962533824838396050501617414115264464863188804145912927544061672741017443453 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G006082P02AtanH1 : Rat := ((2464347109269074617251167726051409712761915790888273995599320126245720148588467840732594568999271003 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G006082P02AtanH2 : Rat := ((1222819339986377347040944143860558115421542684258251849062570956416029094413 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G006082P02AtanH3 : Rat := ((144482071513761766968743660433643490627996759286799 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G006082P02AtanH4 : Rat := ((13278180034652426793331775 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G006082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G006082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G006082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G006082P02AtanP1 : Rat := ((2222664567610458715129 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G006082P02AtanP2 : Rat := ((4940237780110987400839810111162949573486641 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G006082P02AtanP3 : Rat := ((10980491469423240230908368576822396956209396455129920429506091689 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G006082P02AtanP4 : Rat := ((24405949324035936701477985481531583120515834908790268158467789833953780215545405462881 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G006082P02AtanP5 : Rat := ((54246238801431102406884438855746908145720923604973166808373489482489488744166228230348141328356672762626649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G006082P02AtanP6 : Rat := ((120571192910076549450832994850071370963160990091538941774055320139238423729430331888641751284739182687166172329952557959674872721 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G006082P02AtanH6_exact : hsum (-q11EdgeS001G006082P02AtanDown ^ 2) 6 0 = q11EdgeS001G006082P02AtanH6 := by
  have hBridge1 : q11EdgeS001G006082P02AtanDown = N3.frac (47145143627) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47145143627 : Int) * (47145143627 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2222664567610458715129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G006082P02AtanDown * q11EdgeS001G006082P02AtanDown) = N3.frac (2222664567610458715129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P02AtanDown ^ 2) = (q11EdgeS001G006082P02AtanDown * q11EdgeS001G006082P02AtanDown) := pow_two q11EdgeS001G006082P02AtanDown
  have hBridge8 : (q11EdgeS001G006082P02AtanDown ^ 2) = N3.frac (2222664567610458715129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G006082P02AtanDown ^ 2)) = N3.frac (-2222664567610458715129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2222664567610458715129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G006082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G006082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G006082P02AtanH5_exact : hsum (-q11EdgeS001G006082P02AtanDown ^ 2) 5 1 = q11EdgeS001G006082P02AtanH5 := by
  have hBridge1 : q11EdgeS001G006082P02AtanDown = N3.frac (47145143627) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47145143627 : Int) * (47145143627 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2222664567610458715129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G006082P02AtanDown * q11EdgeS001G006082P02AtanDown) = N3.frac (2222664567610458715129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P02AtanDown ^ 2) = (q11EdgeS001G006082P02AtanDown * q11EdgeS001G006082P02AtanDown) := pow_two q11EdgeS001G006082P02AtanDown
  have hBridge8 : (q11EdgeS001G006082P02AtanDown ^ 2) = N3.frac (2222664567610458715129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G006082P02AtanDown ^ 2)) = N3.frac (-2222664567610458715129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2222664567610458715129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G006082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G006082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2222664567610458715129 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G006082P02AtanDown ^ 2)) * q11EdgeS001G006082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G006082P02AtanDown ^ 2)) * q11EdgeS001G006082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G006082P02AtanDown ^ 2)) * q11EdgeS001G006082P02AtanH6)) = q11EdgeS001G006082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G006082P02AtanDown ^ 2) 5 0 q11EdgeS001G006082P02AtanH6 q11EdgeS001G006082P02AtanH5 q11EdgeS001G006082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_6489e81a4ff2d977 : q11EdgeS001G006082P02AtanH4 = N3.frac (13278180034652426793331775) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G006082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082P02AtanH4_exact : hsum (-q11EdgeS001G006082P02AtanDown ^ 2) 4 2 = q11EdgeS001G006082P02AtanH4 := by
  have hBridge1 : q11EdgeS001G006082P02AtanDown = N3.frac (47145143627) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47145143627 : Int) * (47145143627 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2222664567610458715129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G006082P02AtanDown * q11EdgeS001G006082P02AtanDown) = N3.frac (2222664567610458715129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P02AtanDown ^ 2) = (q11EdgeS001G006082P02AtanDown * q11EdgeS001G006082P02AtanDown) := pow_two q11EdgeS001G006082P02AtanDown
  have hBridge8 : (q11EdgeS001G006082P02AtanDown ^ 2) = N3.frac (2222664567610458715129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G006082P02AtanDown ^ 2)) = N3.frac (-2222664567610458715129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2222664567610458715129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G006082P02AtanH4 = N3.frac (13278180034652426793331775) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6489e81a4ff2d977
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G006082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2222664567610458715129 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-2222664567610458715129 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G006082P02AtanDown ^ 2)) * q11EdgeS001G006082P02AtanH5) = N3.frac (-2222664567610458715129) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-2222664567610458715129 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13278180034652426793331775 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G006082P02AtanDown ^ 2)) * q11EdgeS001G006082P02AtanH5)) = N3.frac (13278180034652426793331775) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13278180034652426793331775 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13278180034652426793331775 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G006082P02AtanDown ^ 2)) * q11EdgeS001G006082P02AtanH5)) = q11EdgeS001G006082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G006082P02AtanDown ^ 2) 4 1 q11EdgeS001G006082P02AtanH5 q11EdgeS001G006082P02AtanH4 q11EdgeS001G006082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_ba057478eadbbd6c : q11EdgeS001G006082P02AtanH3 = N3.frac (144482071513761766968743660433643490627996759286799) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G006082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082P02AtanH3_exact : hsum (-q11EdgeS001G006082P02AtanDown ^ 2) 3 3 = q11EdgeS001G006082P02AtanH3 := by
  have hBridge1 : q11EdgeS001G006082P02AtanDown = N3.frac (47145143627) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47145143627 : Int) * (47145143627 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2222664567610458715129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G006082P02AtanDown * q11EdgeS001G006082P02AtanDown) = N3.frac (2222664567610458715129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P02AtanDown ^ 2) = (q11EdgeS001G006082P02AtanDown * q11EdgeS001G006082P02AtanDown) := pow_two q11EdgeS001G006082P02AtanDown
  have hBridge8 : (q11EdgeS001G006082P02AtanDown ^ 2) = N3.frac (2222664567610458715129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G006082P02AtanDown ^ 2)) = N3.frac (-2222664567610458715129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2222664567610458715129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G006082P02AtanH3 = N3.frac (144482071513761766968743660433643490627996759286799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ba057478eadbbd6c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G006082P02AtanH4 = N3.frac (13278180034652426793331775) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6489e81a4ff2d977
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2222664567610458715129 : Int) * (13278180034652426793331775 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-29512940285374561917305429324075473991508923975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G006082P02AtanDown ^ 2)) * q11EdgeS001G006082P02AtanH4) = N3.frac (-29512940285374561917305429324075473991508923975) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-29512940285374561917305429324075473991508923975 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144482071513761766968743660433643490627996759286799 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G006082P02AtanDown ^ 2)) * q11EdgeS001G006082P02AtanH4)) = N3.frac (144482071513761766968743660433643490627996759286799) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144482071513761766968743660433643490627996759286799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144482071513761766968743660433643490627996759286799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G006082P02AtanDown ^ 2)) * q11EdgeS001G006082P02AtanH4)) = q11EdgeS001G006082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G006082P02AtanDown ^ 2) 3 2 q11EdgeS001G006082P02AtanH4 q11EdgeS001G006082P02AtanH3 q11EdgeS001G006082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a572f87e8fb31024 : q11EdgeS001G006082P02AtanH2 = N3.frac (1222819339986377347040944143860558115421542684258251849062570956416029094413) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G006082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082P02AtanH2_exact : hsum (-q11EdgeS001G006082P02AtanDown ^ 2) 2 4 = q11EdgeS001G006082P02AtanH2 := by
  have hBridge1 : q11EdgeS001G006082P02AtanDown = N3.frac (47145143627) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47145143627 : Int) * (47145143627 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2222664567610458715129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G006082P02AtanDown * q11EdgeS001G006082P02AtanDown) = N3.frac (2222664567610458715129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P02AtanDown ^ 2) = (q11EdgeS001G006082P02AtanDown * q11EdgeS001G006082P02AtanDown) := pow_two q11EdgeS001G006082P02AtanDown
  have hBridge8 : (q11EdgeS001G006082P02AtanDown ^ 2) = N3.frac (2222664567610458715129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G006082P02AtanDown ^ 2)) = N3.frac (-2222664567610458715129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2222664567610458715129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G006082P02AtanH2 = N3.frac (1222819339986377347040944143860558115421542684258251849062570956416029094413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a572f87e8fb31024
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G006082P02AtanH3 = N3.frac (144482071513761766968743660433643490627996759286799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ba057478eadbbd6c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2222664567610458715129 : Int) * (144482071513761766968743660433643490627996759286799 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-321135181008598672056204830856883209380731255310417783140428215951282071 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G006082P02AtanDown ^ 2)) * q11EdgeS001G006082P02AtanH3) = N3.frac (-321135181008598672056204830856883209380731255310417783140428215951282071) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-321135181008598672056204830856883209380731255310417783140428215951282071 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1222819339986377347040944143860558115421542684258251849062570956416029094413 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G006082P02AtanDown ^ 2)) * q11EdgeS001G006082P02AtanH3)) = N3.frac (1222819339986377347040944143860558115421542684258251849062570956416029094413) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1222819339986377347040944143860558115421542684258251849062570956416029094413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1222819339986377347040944143860558115421542684258251849062570956416029094413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G006082P02AtanDown ^ 2)) * q11EdgeS001G006082P02AtanH3)) = q11EdgeS001G006082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G006082P02AtanDown ^ 2) 2 3 q11EdgeS001G006082P02AtanH3 q11EdgeS001G006082P02AtanH2 q11EdgeS001G006082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_84ce3da72cfc73f5 : q11EdgeS001G006082P02AtanH1 = N3.frac (2464347109269074617251167726051409712761915790888273995599320126245720148588467840732594568999271003) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G006082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082P02AtanH1_exact : hsum (-q11EdgeS001G006082P02AtanDown ^ 2) 1 5 = q11EdgeS001G006082P02AtanH1 := by
  have hBridge1 : q11EdgeS001G006082P02AtanDown = N3.frac (47145143627) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47145143627 : Int) * (47145143627 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2222664567610458715129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G006082P02AtanDown * q11EdgeS001G006082P02AtanDown) = N3.frac (2222664567610458715129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P02AtanDown ^ 2) = (q11EdgeS001G006082P02AtanDown * q11EdgeS001G006082P02AtanDown) := pow_two q11EdgeS001G006082P02AtanDown
  have hBridge8 : (q11EdgeS001G006082P02AtanDown ^ 2) = N3.frac (2222664567610458715129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G006082P02AtanDown ^ 2)) = N3.frac (-2222664567610458715129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2222664567610458715129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G006082P02AtanH1 = N3.frac (2464347109269074617251167726051409712761915790888273995599320126245720148588467840732594568999271003) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_84ce3da72cfc73f5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G006082P02AtanH2 = N3.frac (1222819339986377347040944143860558115421542684258251849062570956416029094413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a572f87e8fb31024
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2222664567610458715129 : Int) * (1222819339986377347040944143860558115421542684258251849062570956416029094413 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-2717917219576527915082344574422979604207932433659953689512930788943634688171994543926641412474277 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G006082P02AtanDown ^ 2)) * q11EdgeS001G006082P02AtanH2) = N3.frac (-2717917219576527915082344574422979604207932433659953689512930788943634688171994543926641412474277) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-2717917219576527915082344574422979604207932433659953689512930788943634688171994543926641412474277 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2464347109269074617251167726051409712761915790888273995599320126245720148588467840732594568999271003 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G006082P02AtanDown ^ 2)) * q11EdgeS001G006082P02AtanH2)) = N3.frac (2464347109269074617251167726051409712761915790888273995599320126245720148588467840732594568999271003) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2464347109269074617251167726051409712761915790888273995599320126245720148588467840732594568999271003 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2464347109269074617251167726051409712761915790888273995599320126245720148588467840732594568999271003 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G006082P02AtanDown ^ 2)) * q11EdgeS001G006082P02AtanH2)) = q11EdgeS001G006082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G006082P02AtanDown ^ 2) 1 4 q11EdgeS001G006082P02AtanH2 q11EdgeS001G006082P02AtanH1 q11EdgeS001G006082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_da4a1afcbbb6879e : q11EdgeS001G006082P02AtanH0 = N3.frac (8942018410569072631567160408889185738055554797983962533824838396050501617414115264464863188804145912927544061672741017443453) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G006082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082P02AtanH0_exact : hsum (-q11EdgeS001G006082P02AtanDown ^ 2) 0 6 = q11EdgeS001G006082P02AtanH0 := by
  have hBridge1 : q11EdgeS001G006082P02AtanDown = N3.frac (47145143627) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47145143627 : Int) * (47145143627 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2222664567610458715129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G006082P02AtanDown * q11EdgeS001G006082P02AtanDown) = N3.frac (2222664567610458715129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P02AtanDown ^ 2) = (q11EdgeS001G006082P02AtanDown * q11EdgeS001G006082P02AtanDown) := pow_two q11EdgeS001G006082P02AtanDown
  have hBridge8 : (q11EdgeS001G006082P02AtanDown ^ 2) = N3.frac (2222664567610458715129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G006082P02AtanDown ^ 2)) = N3.frac (-2222664567610458715129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2222664567610458715129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G006082P02AtanH0 = N3.frac (8942018410569072631567160408889185738055554797983962533824838396050501617414115264464863188804145912927544061672741017443453) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_da4a1afcbbb6879e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G006082P02AtanH1 = N3.frac (2464347109269074617251167726051409712761915790888273995599320126245720148588467840732594568999271003) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_84ce3da72cfc73f5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2222664567610458715129 : Int) * (2464347109269074617251167726051409712761915790888273995599320126245720148588467840732594568999271003 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-5477417002065631590599522101250406496875774169296938133396274362842392874239474926857960311531672997860429212829047104387 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G006082P02AtanDown ^ 2)) * q11EdgeS001G006082P02AtanH1) = N3.frac (-5477417002065631590599522101250406496875774169296938133396274362842392874239474926857960311531672997860429212829047104387) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-5477417002065631590599522101250406496875774169296938133396274362842392874239474926857960311531672997860429212829047104387 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8942018410569072631567160408889185738055554797983962533824838396050501617414115264464863188804145912927544061672741017443453 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G006082P02AtanDown ^ 2)) * q11EdgeS001G006082P02AtanH1)) = N3.frac (8942018410569072631567160408889185738055554797983962533824838396050501617414115264464863188804145912927544061672741017443453) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8942018410569072631567160408889185738055554797983962533824838396050501617414115264464863188804145912927544061672741017443453 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8942018410569072631567160408889185738055554797983962533824838396050501617414115264464863188804145912927544061672741017443453 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G006082P02AtanDown ^ 2)) * q11EdgeS001G006082P02AtanH1)) = q11EdgeS001G006082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G006082P02AtanDown ^ 2) 0 5 q11EdgeS001G006082P02AtanH1 q11EdgeS001G006082P02AtanH0 q11EdgeS001G006082P02AtanH1_exact hBridge33
theorem q11EdgeS001G006082P02AtanP0_exact : (q11EdgeS001G006082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G006082P02AtanP0 := by
  have hBridge1 : q11EdgeS001G006082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G006082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a56851d2c820cbbe : q11EdgeS001G006082P02AtanP1 = N3.frac (2222664567610458715129) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G006082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082P02AtanP1_exact : (q11EdgeS001G006082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G006082P02AtanP1 := by
  have hBridge1 : q11EdgeS001G006082P02AtanP1 = N3.frac (2222664567610458715129) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a56851d2c820cbbe
  have hBridge2 : q11EdgeS001G006082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G006082P02AtanDown = N3.frac (47145143627) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47145143627 : Int) * (47145143627 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2222664567610458715129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G006082P02AtanDown * q11EdgeS001G006082P02AtanDown) = N3.frac (2222664567610458715129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082P02AtanDown ^ 2) = (q11EdgeS001G006082P02AtanDown * q11EdgeS001G006082P02AtanDown) := pow_two q11EdgeS001G006082P02AtanDown
  have hBridge10 : (q11EdgeS001G006082P02AtanDown ^ 2) = N3.frac (2222664567610458715129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2222664567610458715129 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2222664567610458715129 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G006082P02AtanP0 * (q11EdgeS001G006082P02AtanDown ^ 2)) = N3.frac (2222664567610458715129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2222664567610458715129 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2222664567610458715129 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G006082P02AtanP0 * (q11EdgeS001G006082P02AtanDown ^ 2)) = q11EdgeS001G006082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082P02AtanDown ^ 2) 0 q11EdgeS001G006082P02AtanP0 q11EdgeS001G006082P02AtanP1 q11EdgeS001G006082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_5d38fe655f642639 : q11EdgeS001G006082P02AtanP2 = N3.frac (4940237780110987400839810111162949573486641) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G006082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082P02AtanP2_exact : (q11EdgeS001G006082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G006082P02AtanP2 := by
  have hBridge1 : q11EdgeS001G006082P02AtanP2 = N3.frac (4940237780110987400839810111162949573486641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5d38fe655f642639
  have hBridge2 : q11EdgeS001G006082P02AtanP1 = N3.frac (2222664567610458715129) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a56851d2c820cbbe
  have hBridge3 : q11EdgeS001G006082P02AtanDown = N3.frac (47145143627) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47145143627 : Int) * (47145143627 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2222664567610458715129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G006082P02AtanDown * q11EdgeS001G006082P02AtanDown) = N3.frac (2222664567610458715129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082P02AtanDown ^ 2) = (q11EdgeS001G006082P02AtanDown * q11EdgeS001G006082P02AtanDown) := pow_two q11EdgeS001G006082P02AtanDown
  have hBridge10 : (q11EdgeS001G006082P02AtanDown ^ 2) = N3.frac (2222664567610458715129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2222664567610458715129 : Int) * (2222664567610458715129 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (4940237780110987400839810111162949573486641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G006082P02AtanP1 * (q11EdgeS001G006082P02AtanDown ^ 2)) = N3.frac (4940237780110987400839810111162949573486641) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4940237780110987400839810111162949573486641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (4940237780110987400839810111162949573486641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G006082P02AtanP1 * (q11EdgeS001G006082P02AtanDown ^ 2)) = q11EdgeS001G006082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082P02AtanDown ^ 2) 1 q11EdgeS001G006082P02AtanP1 q11EdgeS001G006082P02AtanP2 q11EdgeS001G006082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_cca4f1363fd8262e : q11EdgeS001G006082P02AtanP3 = N3.frac (10980491469423240230908368576822396956209396455129920429506091689) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G006082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082P02AtanP3_exact : (q11EdgeS001G006082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G006082P02AtanP3 := by
  have hBridge1 : q11EdgeS001G006082P02AtanP3 = N3.frac (10980491469423240230908368576822396956209396455129920429506091689) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cca4f1363fd8262e
  have hBridge2 : q11EdgeS001G006082P02AtanP2 = N3.frac (4940237780110987400839810111162949573486641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5d38fe655f642639
  have hBridge3 : q11EdgeS001G006082P02AtanDown = N3.frac (47145143627) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47145143627 : Int) * (47145143627 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2222664567610458715129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G006082P02AtanDown * q11EdgeS001G006082P02AtanDown) = N3.frac (2222664567610458715129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082P02AtanDown ^ 2) = (q11EdgeS001G006082P02AtanDown * q11EdgeS001G006082P02AtanDown) := pow_two q11EdgeS001G006082P02AtanDown
  have hBridge10 : (q11EdgeS001G006082P02AtanDown ^ 2) = N3.frac (2222664567610458715129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4940237780110987400839810111162949573486641 : Int) * (2222664567610458715129 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (10980491469423240230908368576822396956209396455129920429506091689 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G006082P02AtanP2 * (q11EdgeS001G006082P02AtanDown ^ 2)) = N3.frac (10980491469423240230908368576822396956209396455129920429506091689) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10980491469423240230908368576822396956209396455129920429506091689 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (10980491469423240230908368576822396956209396455129920429506091689 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G006082P02AtanP2 * (q11EdgeS001G006082P02AtanDown ^ 2)) = q11EdgeS001G006082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082P02AtanDown ^ 2) 2 q11EdgeS001G006082P02AtanP2 q11EdgeS001G006082P02AtanP3 q11EdgeS001G006082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_bc1a43dd77bbae9a : q11EdgeS001G006082P02AtanP4 = N3.frac (24405949324035936701477985481531583120515834908790268158467789833953780215545405462881) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G006082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082P02AtanP4_exact : (q11EdgeS001G006082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G006082P02AtanP4 := by
  have hBridge1 : q11EdgeS001G006082P02AtanP4 = N3.frac (24405949324035936701477985481531583120515834908790268158467789833953780215545405462881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bc1a43dd77bbae9a
  have hBridge2 : q11EdgeS001G006082P02AtanP3 = N3.frac (10980491469423240230908368576822396956209396455129920429506091689) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cca4f1363fd8262e
  have hBridge3 : q11EdgeS001G006082P02AtanDown = N3.frac (47145143627) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47145143627 : Int) * (47145143627 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2222664567610458715129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G006082P02AtanDown * q11EdgeS001G006082P02AtanDown) = N3.frac (2222664567610458715129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082P02AtanDown ^ 2) = (q11EdgeS001G006082P02AtanDown * q11EdgeS001G006082P02AtanDown) := pow_two q11EdgeS001G006082P02AtanDown
  have hBridge10 : (q11EdgeS001G006082P02AtanDown ^ 2) = N3.frac (2222664567610458715129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10980491469423240230908368576822396956209396455129920429506091689 : Int) * (2222664567610458715129 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (24405949324035936701477985481531583120515834908790268158467789833953780215545405462881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G006082P02AtanP3 * (q11EdgeS001G006082P02AtanDown ^ 2)) = N3.frac (24405949324035936701477985481531583120515834908790268158467789833953780215545405462881) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (24405949324035936701477985481531583120515834908790268158467789833953780215545405462881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (24405949324035936701477985481531583120515834908790268158467789833953780215545405462881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G006082P02AtanP3 * (q11EdgeS001G006082P02AtanDown ^ 2)) = q11EdgeS001G006082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082P02AtanDown ^ 2) 3 q11EdgeS001G006082P02AtanP3 q11EdgeS001G006082P02AtanP4 q11EdgeS001G006082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_323838f47441f011 : q11EdgeS001G006082P02AtanP5 = N3.frac (54246238801431102406884438855746908145720923604973166808373489482489488744166228230348141328356672762626649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G006082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082P02AtanP5_exact : (q11EdgeS001G006082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G006082P02AtanP5 := by
  have hBridge1 : q11EdgeS001G006082P02AtanP5 = N3.frac (54246238801431102406884438855746908145720923604973166808373489482489488744166228230348141328356672762626649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_323838f47441f011
  have hBridge2 : q11EdgeS001G006082P02AtanP4 = N3.frac (24405949324035936701477985481531583120515834908790268158467789833953780215545405462881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bc1a43dd77bbae9a
  have hBridge3 : q11EdgeS001G006082P02AtanDown = N3.frac (47145143627) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47145143627 : Int) * (47145143627 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2222664567610458715129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G006082P02AtanDown * q11EdgeS001G006082P02AtanDown) = N3.frac (2222664567610458715129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082P02AtanDown ^ 2) = (q11EdgeS001G006082P02AtanDown * q11EdgeS001G006082P02AtanDown) := pow_two q11EdgeS001G006082P02AtanDown
  have hBridge10 : (q11EdgeS001G006082P02AtanDown ^ 2) = N3.frac (2222664567610458715129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (24405949324035936701477985481531583120515834908790268158467789833953780215545405462881 : Int) * (2222664567610458715129 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (54246238801431102406884438855746908145720923604973166808373489482489488744166228230348141328356672762626649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G006082P02AtanP4 * (q11EdgeS001G006082P02AtanDown ^ 2)) = N3.frac (54246238801431102406884438855746908145720923604973166808373489482489488744166228230348141328356672762626649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (54246238801431102406884438855746908145720923604973166808373489482489488744166228230348141328356672762626649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (54246238801431102406884438855746908145720923604973166808373489482489488744166228230348141328356672762626649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G006082P02AtanP4 * (q11EdgeS001G006082P02AtanDown ^ 2)) = q11EdgeS001G006082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082P02AtanDown ^ 2) 4 q11EdgeS001G006082P02AtanP4 q11EdgeS001G006082P02AtanP5 q11EdgeS001G006082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_18f9ae198d214dc7 : q11EdgeS001G006082P02AtanP6 = N3.frac (120571192910076549450832994850071370963160990091538941774055320139238423729430331888641751284739182687166172329952557959674872721) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G006082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082P02AtanP6_exact : (q11EdgeS001G006082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G006082P02AtanP6 := by
  have hBridge1 : q11EdgeS001G006082P02AtanP6 = N3.frac (120571192910076549450832994850071370963160990091538941774055320139238423729430331888641751284739182687166172329952557959674872721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_18f9ae198d214dc7
  have hBridge2 : q11EdgeS001G006082P02AtanP5 = N3.frac (54246238801431102406884438855746908145720923604973166808373489482489488744166228230348141328356672762626649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_323838f47441f011
  have hBridge3 : q11EdgeS001G006082P02AtanDown = N3.frac (47145143627) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47145143627 : Int) * (47145143627 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2222664567610458715129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G006082P02AtanDown * q11EdgeS001G006082P02AtanDown) = N3.frac (2222664567610458715129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082P02AtanDown ^ 2) = (q11EdgeS001G006082P02AtanDown * q11EdgeS001G006082P02AtanDown) := pow_two q11EdgeS001G006082P02AtanDown
  have hBridge10 : (q11EdgeS001G006082P02AtanDown ^ 2) = N3.frac (2222664567610458715129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (54246238801431102406884438855746908145720923604973166808373489482489488744166228230348141328356672762626649 : Int) * (2222664567610458715129 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (120571192910076549450832994850071370963160990091538941774055320139238423729430331888641751284739182687166172329952557959674872721 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G006082P02AtanP5 * (q11EdgeS001G006082P02AtanDown ^ 2)) = N3.frac (120571192910076549450832994850071370963160990091538941774055320139238423729430331888641751284739182687166172329952557959674872721) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (120571192910076549450832994850071370963160990091538941774055320139238423729430331888641751284739182687166172329952557959674872721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (120571192910076549450832994850071370963160990091538941774055320139238423729430331888641751284739182687166172329952557959674872721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G006082P02AtanP5 * (q11EdgeS001G006082P02AtanDown ^ 2)) = q11EdgeS001G006082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082P02AtanDown ^ 2) 5 q11EdgeS001G006082P02AtanP5 q11EdgeS001G006082P02AtanP6 q11EdgeS001G006082P02AtanP5_exact hBridge19
def q11EdgeS001G006082P02AtanSeries : QI := ⟨((6625452248868938581694747470958066330659520480595487095286139303035507217882632170173344654250545122780523381565227851741020196064474185694802451501266622633773 : Rat) / (45045 * 2 ^ 520)), ((6625452249009557784536250555698931702484494009628293877367506800784610044820854814088958593697934738790452569882257205129198115885124432956329656488499306146003 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G006082P02AtanShifted : QI := ⟨((6625452248868938581694747470958066330659520480595487095286139303035507217882632170173344654250545122780523381565227851741020196064474185694802451501266622633773 : Rat) / (45045 * 2 ^ 520)), ((6625452249009557784536250555698931702484494009628293877367506800784610044820854814088958593697934738790452569882257205129198115885124432956329656488499306146003 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G006082P02AtanPositive : QI := ⟨((4505904122802970552518789386055506683754880436198931586194417679003640213124140212760319849175560685270967175008640114938999309204366988826363807517509119616622646940813968057 : Rat) / (859165191650390625 * 2 ^ 520)), ((4505904122805652650976403619286904763786339726374738779488201282299662452949458676280620636551730999262124343127136388064849198972723758109414966515251787273780039304570780999 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G006082P02AtanValue : QI := ⟨((1679992543543 : Rat) / 1099511627776), ((1679992543545 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_f85d005be3adf2fa : q11EdgeS001G006082P02AtanSeries.lo = N3.frac (6625452248868938581694747470958066330659520480595487095286139303035507217882632170173344654250545122780523381565227851741020196064474185694802451501266622633773) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G006082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4a16f086e493323b : q11EdgeS001G006082P02AtanSeries.hi = N3.frac (6625452249009557784536250555698931702484494009628293877367506800784610044820854814088958593697934738790452569882257205129198115885124432956329656488499306146003) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G006082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082P02AtanSeries_exact : atser q11EdgeS001G006082P02AtanRatio = q11EdgeS001G006082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G006082P02AtanRatio q11EdgeS001G006082P02AtanDown q11EdgeS001G006082P02AtanUp q11EdgeS001G006082P02AtanH0 q11EdgeS001G006082P02AtanP6 q11EdgeS001G006082P02AtanSeries
    q11EdgeS001G006082P02AtanDown_exact q11EdgeS001G006082P02AtanUp_exact q11EdgeS001G006082P02AtanH0_exact q11EdgeS001G006082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G006082P02AtanDown = N3.frac (47145143627) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G006082P02AtanUp = N3.frac (11786285907) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G006082P02AtanH0 = N3.frac (8942018410569072631567160408889185738055554797983962533824838396050501617414115264464863188804145912927544061672741017443453) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_da4a1afcbbb6879e
  have hBridge7 : q11EdgeS001G006082P02AtanP6 = N3.frac (120571192910076549450832994850071370963160990091538941774055320139238423729430331888641751284739182687166172329952557959674872721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_18f9ae198d214dc7
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (47145143627 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47145143627 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G006082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (47145143627 : Int) * (8942018410569072631567160408889185738055554797983962533824838396050501617414115264464863188804145912927544061672741017443453 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (421572742281557184019428631573628709147709130656122883699758851841865208298384268480329064331076677438034100831932321138145704035824031 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G006082P02AtanDown * q11EdgeS001G006082P02AtanH0) = N3.frac (421572742281557184019428631573628709147709130656122883699758851841865208298384268480329064331076677438034100831932321138145704035824031) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (47145143627 : Int) * (120571192910076549450832994850071370963160990091538941774055320139238423729430331888641751284739182687166172329952557959674872721 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (5684346207024283019424089516997166115259022203789127287401428250207861125121077983780293534267840541021041004111446579104913948654489299067 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G006082P02AtanDown * q11EdgeS001G006082P02AtanP6) = N3.frac (5684346207024283019424089516997166115259022203789127287401428250207861125121077983780293534267840541021041004111446579104913948654489299067) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (5684346207024283019424089516997166115259022203789127287401428250207861125121077983780293534267840541021041004111446579104913948654489299067 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (5684346207024283019424089516997166115259022203789127287401428250207861125121077983780293534267840541021041004111446579104913948654489299067 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G006082P02AtanDown * q11EdgeS001G006082P02AtanP6) / (13 : Rat)) = N3.frac (5684346207024283019424089516997166115259022203789127287401428250207861125121077983780293534267840541021041004111446579104913948654489299067) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((421572742281557184019428631573628709147709130656122883699758851841865208298384268480329064331076677438034100831932321138145704035824031 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (5684346207024283019424089516997166115259022203789127287401428250207861125121077983780293534267840541021041004111446579104913948654489299067 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6625452248868938581694747470958066330659520480595487095286139303035507217882632170173344654250545122780523381565227851741020196064474185694802451501266622633773 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G006082P02AtanDown * q11EdgeS001G006082P02AtanH0) - ((q11EdgeS001G006082P02AtanDown * q11EdgeS001G006082P02AtanP6) / (13 : Rat))) = N3.frac (6625452248868938581694747470958066330659520480595487095286139303035507217882632170173344654250545122780523381565227851741020196064474185694802451501266622633773) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((421572742281557184019428631573628709147709130656122883699758851841865208298384268480329064331076677438034100831932321138145704035824031 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (5684346207024283019424089516997166115259022203789127287401428250207861125121077983780293534267840541021041004111446579104913948654489299067 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6625452248868938621087266685636347655268460833385848274031163175294159319574529944113822251339615550377957574041362801016834354556798978891856115676877465168083 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G006082P02AtanDown * q11EdgeS001G006082P02AtanH0) + ((q11EdgeS001G006082P02AtanDown * q11EdgeS001G006082P02AtanP6) / (13 : Rat))) = N3.frac (6625452248868938621087266685636347655268460833385848274031163175294159319574529944113822251339615550377957574041362801016834354556798978891856115676877465168083) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((11786285907 : Int) * 1099511627776 - (47145143627 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G006082P02AtanUp - q11EdgeS001G006082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((6625452248868938621087266685636347655268460833385848274031163175294159319574529944113822251339615550377957574041362801016834354556798978891856115676877465168083 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6625452249009557784536250555698931702484494009628293877367506800784610044820854814088958593697934738790452569882257205129198115885124432956329656488499306146003 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G006082P02AtanDown * q11EdgeS001G006082P02AtanH0) + ((q11EdgeS001G006082P02AtanDown * q11EdgeS001G006082P02AtanP6) / (13 : Rat))) + (q11EdgeS001G006082P02AtanUp - q11EdgeS001G006082P02AtanDown)) = N3.frac (6625452249009557784536250555698931702484494009628293877367506800784610044820854814088958593697934738790452569882257205129198115885124432956329656488499306146003) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G006082P02AtanSeries.lo = N3.frac (6625452248868938581694747470958066330659520480595487095286139303035507217882632170173344654250545122780523381565227851741020196064474185694802451501266622633773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f85d005be3adf2fa
  have hBridge52 : q11EdgeS001G006082P02AtanSeries.hi = N3.frac (6625452249009557784536250555698931702484494009628293877367506800784610044820854814088958593697934738790452569882257205129198115885124432956329656488499306146003) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4a16f086e493323b
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (6625452248868938581694747470958066330659520480595487095286139303035507217882632170173344654250545122780523381565227851741020196064474185694802451501266622633773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (6625452248868938581694747470958066330659520480595487095286139303035507217882632170173344654250545122780523381565227851741020196064474185694802451501266622633773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G006082P02AtanDown * q11EdgeS001G006082P02AtanH0) - ((q11EdgeS001G006082P02AtanDown * q11EdgeS001G006082P02AtanP6) / (13 : Rat))) = q11EdgeS001G006082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (6625452249009557784536250555698931702484494009628293877367506800784610044820854814088958593697934738790452569882257205129198115885124432956329656488499306146003 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (6625452249009557784536250555698931702484494009628293877367506800784610044820854814088958593697934738790452569882257205129198115885124432956329656488499306146003 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G006082P02AtanDown * q11EdgeS001G006082P02AtanH0) + ((q11EdgeS001G006082P02AtanDown * q11EdgeS001G006082P02AtanP6) / (13 : Rat))) + (q11EdgeS001G006082P02AtanUp - q11EdgeS001G006082P02AtanDown)) = q11EdgeS001G006082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_009b30575c9835fd : q11EdgeS001G006082P02AtanShifted.lo = N3.frac (6625452248868938581694747470958066330659520480595487095286139303035507217882632170173344654250545122780523381565227851741020196064474185694802451501266622633773) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G006082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a3aa61e49d96d09a : q11EdgeS001G006082P02AtanShifted.hi = N3.frac (6625452249009557784536250555698931702484494009628293877367506800784610044820854814088958593697934738790452569882257205129198115885124432956329656488499306146003) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G006082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082P02AtanShifted_exact : atanS q11EdgeS001G006082P02AtanReduced = q11EdgeS001G006082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G006082P02AtanReduced q11EdgeS001G006082P02AtanRatio q11EdgeS001G006082P02AtanIndex q11EdgeS001G006082P02AtanSeries q11EdgeS001G006082P02AtanShifted
    q11EdgeS001G006082P02AtanIndex_exact q11EdgeS001G006082P02AtanRatio_exact q11EdgeS001G006082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G006082P02AtanSeries.lo = N3.frac (6625452248868938581694747470958066330659520480595487095286139303035507217882632170173344654250545122780523381565227851741020196064474185694802451501266622633773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f85d005be3adf2fa
  have hBridge5 : q11EdgeS001G006082P02AtanSeries.hi = N3.frac (6625452249009557784536250555698931702484494009628293877367506800784610044820854814088958593697934738790452569882257205129198115885124432956329656488499306146003) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4a16f086e493323b
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (6625452248868938581694747470958066330659520480595487095286139303035507217882632170173344654250545122780523381565227851741020196064474185694802451501266622633773 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6625452248868938581694747470958066330659520480595487095286139303035507217882632170173344654250545122780523381565227851741020196064474185694802451501266622633773 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G006082P02AtanSeries.lo) = N3.frac (6625452248868938581694747470958066330659520480595487095286139303035507217882632170173344654250545122780523381565227851741020196064474185694802451501266622633773) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (6625452249009557784536250555698931702484494009628293877367506800784610044820854814088958593697934738790452569882257205129198115885124432956329656488499306146003 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6625452249009557784536250555698931702484494009628293877367506800784610044820854814088958593697934738790452569882257205129198115885124432956329656488499306146003 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G006082P02AtanSeries.hi) = N3.frac (6625452249009557784536250555698931702484494009628293877367506800784610044820854814088958593697934738790452569882257205129198115885124432956329656488499306146003) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G006082P02AtanShifted.lo = N3.frac (6625452248868938581694747470958066330659520480595487095286139303035507217882632170173344654250545122780523381565227851741020196064474185694802451501266622633773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_009b30575c9835fd
  have hBridge17 : q11EdgeS001G006082P02AtanShifted.hi = N3.frac (6625452249009557784536250555698931702484494009628293877367506800784610044820854814088958593697934738790452569882257205129198115885124432956329656488499306146003) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a3aa61e49d96d09a
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (6625452248868938581694747470958066330659520480595487095286139303035507217882632170173344654250545122780523381565227851741020196064474185694802451501266622633773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (6625452248868938581694747470958066330659520480595487095286139303035507217882632170173344654250545122780523381565227851741020196064474185694802451501266622633773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G006082P02AtanSeries.lo) = q11EdgeS001G006082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (6625452249009557784536250555698931702484494009628293877367506800784610044820854814088958593697934738790452569882257205129198115885124432956329656488499306146003 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (6625452249009557784536250555698931702484494009628293877367506800784610044820854814088958593697934738790452569882257205129198115885124432956329656488499306146003 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G006082P02AtanSeries.hi) = q11EdgeS001G006082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G006082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_efb694e993008434 : q11EdgeS001G006082P02AtanPositive.lo = N3.frac (4505904122802970552518789386055506683754880436198931586194417679003640213124140212760319849175560685270967175008640114938999309204366988826363807517509119616622646940813968057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G006082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cf8087199519de6d : q11EdgeS001G006082P02AtanPositive.hi = N3.frac (4505904122805652650976403619286904763786339726374738779488201282299662452949458676280620636551730999262124343127136388064849198972723758109414966515251787273780039304570780999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G006082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082P02AtanPositive_exact : atanP q11EdgeS001G006082P02AtanMagnitude = q11EdgeS001G006082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G006082P02AtanMagnitude q11EdgeS001G006082P02AtanReduced q11EdgeS001G006082P02AtanShifted q11EdgeS001G006082P02AtanPositive
    q11EdgeS001G006082P02AtanReduced_exact q11EdgeS001G006082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G006082P02AtanMagnitude = N3.frac (9527861231683072247261) (408538095350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (408538095350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 408538095349999999999 rfl
  have hInt7 : (1 : Int) * 408538095350000000000 < (9527861231683072247261 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9119323136333072247260 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G006082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G006082P02AtanShifted.lo = N3.frac (6625452248868938581694747470958066330659520480595487095286139303035507217882632170173344654250545122780523381565227851741020196064474185694802451501266622633773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_009b30575c9835fd
  have hBridge24 : q11EdgeS001G006082P02AtanShifted.hi = N3.frac (6625452249009557784536250555698931702484494009628293877367506800784610044820854814088958593697934738790452569882257205129198115885124432956329656488499306146003) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a3aa61e49d96d09a
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (6625452249009557784536250555698931702484494009628293877367506800784610044820854814088958593697934738790452569882257205129198115885124432956329656488499306146003 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4505904122802970552518789386055506683754880436198931586194417679003640213124140212760319849175560685270967175008640114938999309204366988826363807517509119616622646940813968057 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G006082P02AtanShifted.hi) = N3.frac (4505904122802970552518789386055506683754880436198931586194417679003640213124140212760319849175560685270967175008640114938999309204366988826363807517509119616622646940813968057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (6625452248868938581694747470958066330659520480595487095286139303035507217882632170173344654250545122780523381565227851741020196064474185694802451501266622633773 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4505904122805652650976403619286904763786339726374738779488201282299662452949458676280620636551730999262124343127136388064849198972723758109414966515251787273780039304570780999 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G006082P02AtanShifted.lo) = N3.frac (4505904122805652650976403619286904763786339726374738779488201282299662452949458676280620636551730999262124343127136388064849198972723758109414966515251787273780039304570780999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G006082P02AtanPositive.lo = N3.frac (4505904122802970552518789386055506683754880436198931586194417679003640213124140212760319849175560685270967175008640114938999309204366988826363807517509119616622646940813968057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_efb694e993008434
  have hBridge46 : q11EdgeS001G006082P02AtanPositive.hi = N3.frac (4505904122805652650976403619286904763786339726374738779488201282299662452949458676280620636551730999262124343127136388064849198972723758109414966515251787273780039304570780999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cf8087199519de6d
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4505904122802970552518789386055506683754880436198931586194417679003640213124140212760319849175560685270967175008640114938999309204366988826363807517509119616622646940813968057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4505904122802970552518789386055506683754880436198931586194417679003640213124140212760319849175560685270967175008640114938999309204366988826363807517509119616622646940813968057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G006082P02AtanShifted.hi) = q11EdgeS001G006082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4505904122805652650976403619286904763786339726374738779488201282299662452949458676280620636551730999262124343127136388064849198972723758109414966515251787273780039304570780999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4505904122805652650976403619286904763786339726374738779488201282299662452949458676280620636551730999262124343127136388064849198972723758109414966515251787273780039304570780999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G006082P02AtanShifted.lo) = q11EdgeS001G006082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G006082P02AtanValue_exact : atanI q11EdgeS001G006082P02AtanArgument = q11EdgeS001G006082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G006082P02AtanArgument q11EdgeS001G006082P02AtanMagnitude q11EdgeS001G006082P02AtanPositive q11EdgeS001G006082P02AtanValue
    q11EdgeS001G006082P02AtanMagnitude_exact q11EdgeS001G006082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G006082P02AtanArgument = N3.frac (9527861231683072247261) (408538095350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (408538095350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 408538095349999999999 rfl
  have hInt7 : (0 : Int) * 408538095350000000000 ≤ (9527861231683072247261 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9527861231683072247261 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G006082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G006082P02AtanPositive.lo = N3.frac (4505904122802970552518789386055506683754880436198931586194417679003640213124140212760319849175560685270967175008640114938999309204366988826363807517509119616622646940813968057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_efb694e993008434
  have hBridge10 : q11EdgeS001G006082P02AtanPositive.hi = N3.frac (4505904122805652650976403619286904763786339726374738779488201282299662452949458676280620636551730999262124343127136388064849198972723758109414966515251787273780039304570780999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cf8087199519de6d
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1679992543543 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4505904122802970552518789386055506683754880436198931586194417679003640213124140212760319849175560685270967175008640114938999309204366988826363807517509119616622646940813968057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1365542042111225594079662414831016225965238388645918825275740303704560395835468385295337215619764831653489070975160433583946831016378803702093923964429154240112748749737951232 rfl
  have hInt13 : (4505904122802970552518789386055506683754880436198931586194417679003640213124140212760319849175560685270967175008640114938999309204366988826363807517509119616622646940813968057 : Int) * 1099511627776 < ((1679992543543 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1583455556542408616615220183040967850266734430634278243569756889813246541345502921199000810556642223523744742755358434388256995405809346899649746540839684159887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G006082P02AtanPositive.lo) = N3.frac (1679992543543) 1099511627776 := root129_rdn_cert (1679992543543 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1679992543545 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4505904122805652650976403619286904763786339726374738779488201282299662452949458676280620636551730999262124343127136388064849198972723758109414966515251787273780039304570780999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1365542884444515905105395264589957579612557882543602398338294806420111181447691027908493158869602964294583775237337568247861975710246970591779478748873090745878453218101428223 rfl
  have hInt17 : (4505904122805652650976403619286904763786339726374738779488201282299662452949458676280620636551730999262124343127136388064849198972723758109414966515251787273780039304570780999 : Int) * 1099511627776 ≤ (1679992543545 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1583454714209118305589487333282026496619414936736594670507202387097695755733280278585844867306804090882650038493181299724341850711941180009964191756395747654121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G006082P02AtanPositive.hi) = N3.frac (1679992543545) 1099511627776 := root129_rup_cert (1679992543545 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G006082P02AtanValue.lo = N3.frac (1679992543543) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G006082P02AtanValue.hi = N3.frac (1679992543545) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1679992543543 : Int) * 1099511627776 = (1679992543543 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G006082P02AtanPositive.lo) = q11EdgeS001G006082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1679992543545 : Int) * 1099511627776 = (1679992543545 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G006082P02AtanPositive.hi) = q11EdgeS001G006082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G006082P02 : EV := ⟨⟨((-606952071005 : Rat) / 1099511627776), ((-303476035501 : Rat) / 549755813888)⟩, ⟨((1417113297521 : Rat) / 2199023255552), ((1417113297523 : Rat) / 2199023255552)⟩, ⟨((1679992543543 : Rat) / 1099511627776), ((1679992543545 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G006082P02AtU_exact : edge q11EdgeS001G006082P02U q11EdgeS001G006082Y = q11EdgeS001G006082P02 := by
  refine q11Edge082_exact q11EdgeS001G006082P02U q11EdgeS001G006082Y q11EdgeS001G006082P02LogArgument q11EdgeS001G006082P02AtanArgument q11EdgeS001G006082P02LogValue q11EdgeS001G006082P02AtanValue q11EdgeS001G006082P02
    q11EdgeS001G006082P02LogArgument_exact q11EdgeS001G006082P02AtanArgument_exact q11EdgeS001G006082P02LogValue_exact q11EdgeS001G006082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G006082P02U = N3.frac (9527861231683072247261) (5006365377294567445000) := rfl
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
  have hInt18 : (0 : Int) * 5006365377294567445000 ≤ (9527861231683072247261 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9527861231683072247261 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G006082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1001273075458913489 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1001273075458913488 rfl
  have hInt22 : (0 : Int) * 1001273075458913489 ≤ (81707619070000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 81707619070000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G006082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G006082P02LogValue.lo = N3.frac (1417113297521) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G006082P02LogValue.hi = N3.frac (1417113297523) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1417113297521 : Int) * (2199023255552 : Int) = (1417113297521 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082P02LogValue.lo) = N3.frac (1417113297521) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1417113297523 : Int) * (2199023255552 : Int) = (1417113297523 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082P02LogValue.hi) = N3.frac (1417113297523) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G006082P02AtanValue.lo = N3.frac (1679992543543) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G006082P02AtanValue.hi = N3.frac (1679992543545) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1417113297521 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-781909958031 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082P02LogValue.lo) - (1 : Rat)) = N3.frac (-781909958031) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5006365377294567445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11009113890461116484987534704640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9527861231683072247261 : Int) * (-781909958031 : Int) * (11009113890461116484987534704640000 : Int) = (-7449929575790502988348989364703091 : Int) * 5006365377294567445000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G006082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082P02LogValue.lo) - (1 : Rat))) = N3.frac (-7449929575790502988348989364703091) (11009113890461116484987534704640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1001273075458913489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8600870226922747253896511488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (81707619070000000 : Int) * (1679992543543 : Int) * (8600870226922747253896511488 : Int) = (1072407740533217438789140625 : Int) * 1001273075458913489 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G006082Y * q11EdgeS001G006082P02AtanValue.lo) = N3.frac (1072407740533217438789140625) (8600870226922747253896511488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11009113890461116484987534704640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8600870226922747253896511488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11009113890461116484987534704640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-7449929575790502988348989364703091 : Int) * 8600870226922747253896511488 + (1072407740533217438789140625 : Int) * 11009113890461116484987534704640000) * (11009113890461116484987534704640000 : Int) = (-6077247667907984666698889364703091 : Int) * 11009113890461116484987534704640000 * 8600870226922747253896511488 := rfl
  have hBridge57 : ((q11EdgeS001G006082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G006082Y * q11EdgeS001G006082P02AtanValue.lo)) = N3.frac (-6077247667907984666698889364703091) (11009113890461116484987534704640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1417113297523 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-781909958029 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082P02LogValue.hi) - (1 : Rat)) = N3.frac (-781909958029) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5006365377294567445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11009113890461116484987534704640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (9527861231683072247261 : Int) * (-781909958029 : Int) * (11009113890461116484987534704640000 : Int) = (-7449929575771447265885623220208569 : Int) * 5006365377294567445000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G006082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082P02LogValue.hi) - (1 : Rat))) = N3.frac (-7449929575771447265885623220208569) (11009113890461116484987534704640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1001273075458913489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8600870226922747253896511488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (81707619070000000 : Int) * (1679992543545 : Int) * (8600870226922747253896511488 : Int) = (1072407740534494120337109375 : Int) * 1001273075458913489 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G006082Y * q11EdgeS001G006082P02AtanValue.hi) = N3.frac (1072407740534494120337109375) (8600870226922747253896511488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11009113890461116484987534704640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8600870226922747253896511488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11009113890461116484987534704640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-7449929575771447265885623220208569 : Int) * 8600870226922747253896511488 + (1072407740534494120337109375 : Int) * 11009113890461116484987534704640000) * (11009113890461116484987534704640000 : Int) = (-6077247667887294791854123220208569 : Int) * 11009113890461116484987534704640000 * 8600870226922747253896511488 := rfl
  have hBridge77 : ((q11EdgeS001G006082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G006082Y * q11EdgeS001G006082P02AtanValue.hi)) = N3.frac (-6077247667887294791854123220208569) (11009113890461116484987534704640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11009113890461116484987534704640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-606952071005 : Int) * 11009113890461116484987534704640000 ≤ (-6077247667907984666698889364703091 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5879267517985514754528878614544384 rfl
  have hInt80 : (-6077247667907984666698889364703091 : Int) * 1099511627776 < ((-606952071005 : Int)+1) * 11009113890461116484987534704640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5129846372475601730458656090095615 rfl
  have hBridge81 : (rdn ((q11EdgeS001G006082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G006082Y * q11EdgeS001G006082P02AtanValue.lo))) = N3.frac (-606952071005) 1099511627776 := root129_rdn_cert (-606952071005 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11009113890461116484987534704640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-606952071002 : Int)-1) * 11009113890461116484987534704640000 < (-6077247667887294791854123220208569 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6609797706113820631781314140307455 rfl
  have hInt84 : (-6077247667887294791854123220208569 : Int) * 1099511627776 ≤ (-606952071002 : Int) * 11009113890461116484987534704640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4399316184347295853206220564332544 rfl
  have hBridge85 : (rup ((q11EdgeS001G006082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G006082Y * q11EdgeS001G006082P02AtanValue.hi))) = N3.frac (-606952071002) 1099511627776 := root129_rup_cert (-606952071002 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G006082P02.g.lo = N3.frac (-606952071005) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-606952071005 : Int) * 1099511627776 = (-606952071005 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G006082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G006082Y * q11EdgeS001G006082P02AtanValue.lo))) = q11EdgeS001G006082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G006082P02.g.hi = N3.frac (-303476035501) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-606952071002 : Int) * 549755813888 = (-303476035501 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G006082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G006082Y * q11EdgeS001G006082P02AtanValue.hi))) = q11EdgeS001G006082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G006082P02.l.lo = N3.frac (1417113297521) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1417113297521 : Int) * 2199023255552 = (1417113297521 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082P02LogValue.lo) = q11EdgeS001G006082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G006082P02.l.hi = N3.frac (1417113297523) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1417113297523 : Int) * 2199023255552 = (1417113297523 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082P02LogValue.hi) = q11EdgeS001G006082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G006082P02.a.lo = N3.frac (1679992543543) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1679992543543 : Int) * 1099511627776 = (1679992543543 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G006082P02AtanValue.lo = q11EdgeS001G006082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G006082P02.a.hi = N3.frac (1679992543545) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1679992543545 : Int) * 1099511627776 = (1679992543545 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G006082P02AtanValue.hi = q11EdgeS001G006082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G006082P02_exact : edge (q11EdgeS001G006082X - pinnedEdge 2) q11EdgeS001G006082Y = q11EdgeS001G006082P02 := by
  rw [q11EdgeS001G006082P02U_exact]
  exact q11EdgeS001G006082P02AtU_exact

end Li2Lean.P0.Q11Data
end
