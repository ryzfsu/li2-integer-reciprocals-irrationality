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
def q11EdgeS001G006082P00U : Rat := ((10779452576006714108511 : Rat) / 5006365377294567445000)
def q11EdgeS001G006082P00LogArgument : Rat := ((116363501213729990296191430027925097482637121 : Rat) / 25063694290973776644765473509653828025000000)
def q11EdgeS001G006082P00AtanArgument : Rat := ((10779452576006714108511 : Rat) / 408538095350000000000)
theorem q11EdgeS001G006082P00U_exact : q11EdgeS001G006082X - pinnedEdge 0 = q11EdgeS001G006082P00U := by
  have hBridge1 : q11EdgeS001G006082X = N3.frac (12031043920330355969761) (5006365377294567445000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5006365377294567445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5006365377294567445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031043920330355969761 : Int) * 32 - (8 : Int) * 5006365377294567445000) * (5006365377294567445000 : Int) = (10779452576006714108511 : Int) * 5006365377294567445000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G006082X - pinnedEdge 0) = N3.frac (10779452576006714108511) (5006365377294567445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G006082P00U = N3.frac (10779452576006714108511) (5006365377294567445000) := rfl
  have hInt9 : (5006365377294567445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5006365377294567445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10779452576006714108511 : Int) * 5006365377294567445000 = (10779452576006714108511 : Int) * 5006365377294567445000 := rfl
  have hBridge12 : (q11EdgeS001G006082X - pinnedEdge 0) = q11EdgeS001G006082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G006082P00LogArgument_exact : q11EdgeS001G006082P00U ^ 2 + q11EdgeS001G006082Y ^ 2 = q11EdgeS001G006082P00LogArgument := by
  have hBridge1 : q11EdgeS001G006082P00U = N3.frac (10779452576006714108511) (5006365377294567445000) := rfl
  have hInt2 : (5006365377294567445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5006365377294567445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25063694290973776644765473509653828025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10779452576006714108511 : Int) * (10779452576006714108511 : Int) * (25063694290973776644765473509653828025000000 : Int) = (116196597838377784604568930027925097482637121 : Int) * 5006365377294567445000 * 5006365377294567445000 := rfl
  have hBridge6 : (q11EdgeS001G006082P00U * q11EdgeS001G006082P00U) = N3.frac (116196597838377784604568930027925097482637121) (25063694290973776644765473509653828025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P00U ^ 2) = (q11EdgeS001G006082P00U * q11EdgeS001G006082P00U) := pow_two q11EdgeS001G006082P00U
  have hBridge8 : (q11EdgeS001G006082P00U ^ 2) = N3.frac (116196597838377784604568930027925097482637121) (25063694290973776644765473509653828025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((116196597838377784604568930027925097482637121 : Int) * 1002547771638951065790618940386153121 + (6676135014088227664900000000000000 : Int) * 25063694290973776644765473509653828025000000) * (25063694290973776644765473509653828025000000 : Int) = (116363501213729990296191430027925097482637121 : Int) * 25063694290973776644765473509653828025000000 * 1002547771638951065790618940386153121 := rfl
  have hBridge21 : ((q11EdgeS001G006082P00U ^ 2) + (q11EdgeS001G006082Y ^ 2)) = N3.frac (116363501213729990296191430027925097482637121) (25063694290973776644765473509653828025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G006082P00LogArgument = N3.frac (116363501213729990296191430027925097482637121) (25063694290973776644765473509653828025000000) := rfl
  have hInt23 : (25063694290973776644765473509653828025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25063694290973776644765473509653828025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (116363501213729990296191430027925097482637121 : Int) * 25063694290973776644765473509653828025000000 = (116363501213729990296191430027925097482637121 : Int) * 25063694290973776644765473509653828025000000 := rfl
  have hBridge26 : ((q11EdgeS001G006082P00U ^ 2) + (q11EdgeS001G006082Y ^ 2)) = q11EdgeS001G006082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G006082P00AtanArgument_exact : q11EdgeS001G006082P00U / q11EdgeS001G006082Y = q11EdgeS001G006082P00AtanArgument := by
  have hBridge1 : q11EdgeS001G006082P00U = N3.frac (10779452576006714108511) (5006365377294567445000) := rfl
  have hBridge2 : q11EdgeS001G006082Y = N3.frac (81707619070000000) (1001273075458913489) := rfl
  have hInt3 : (5006365377294567445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001273075458913489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (408538095350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (81707619070000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10779452576006714108511 : Int) * 1001273075458913489 * (408538095350000000000 : Int) = (10779452576006714108511 : Int) * 5006365377294567445000 * (81707619070000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G006082P00U / q11EdgeS001G006082Y) = N3.frac (10779452576006714108511) (408538095350000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G006082P00AtanArgument = N3.frac (10779452576006714108511) (408538095350000000000) := rfl
  have hInt10 : (408538095350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (408538095350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (10779452576006714108511 : Int) * 408538095350000000000 = (10779452576006714108511 : Int) * 408538095350000000000 := rfl
  have hBridge13 : (q11EdgeS001G006082P00U / q11EdgeS001G006082Y) = q11EdgeS001G006082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G006082P00LogK : Int := 2
def q11EdgeS001G006082P00LogDown : Rat := ((1276178814143 : Rat) / 1099511627776)
def q11EdgeS001G006082P00LogUp : Rat := ((19940293971 : Rat) / 17179869184)
def q11EdgeS001G006082P00LogY : Rat := ((176667186367 : Rat) / 2375690441919)
theorem q11EdgeS001G006082P00LogK_exact : logRed q11EdgeS001G006082P00LogArgument = q11EdgeS001G006082P00LogK := by
  have hBridge1 : q11EdgeS001G006082P00LogArgument = N3.frac (116363501213729990296191430027925097482637121) (25063694290973776644765473509653828025000000) := rfl
  have hInt2 : (25063694290973776644765473509653828025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-8638968635874113646813812243186279943710719 : Int) * 116363501213729990296191430027925097482637121 + (40108238860379759111109726683189280781316579 : Int) * 25063694290973776644765473509653828025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G006082P00LogArgument.num = (116363501213729990296191430027925097482637121 : Int) ∧ q11EdgeS001G006082P00LogArgument.den = (25063694290973776644765473509653828025000000 : Nat) := N3.canonical hInt2 (-8638968635874113646813812243186279943710719) (40108238860379759111109726683189280781316579) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 116363501213729990296191430027925097482637121 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (116363501213729990296191430027925097482637121 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 116363501213729990296191430027925097482637121 = 146 := N3.log2 hInt5 hInt6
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
  have hInt21 : (116363501213729990296191430027925097482637121 : Int) * 1 * (100254777163895106579061894038615312100000000 : Int) = (116363501213729990296191430027925097482637121 : Int) * 25063694290973776644765473509653828025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G006082P00LogArgument / pow2z (2 : Int)) = N3.frac (116363501213729990296191430027925097482637121) (100254777163895106579061894038615312100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (116363501213729990296191430027925097482637121 : Int) * 3 ≤ (4 : Int) * 100254777163895106579061894038615312100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51928605014390455427673286070685955952088637 rfl
  have hBridge42 : (q11EdgeS001G006082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (100254777163895106579061894038615312100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100254777163895106579061894038615312099999999 rfl
  have hInt45 : (2 : Int) * 100254777163895106579061894038615312100000000 ≤ (116363501213729990296191430027925097482637121 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 148580949313399757730450502006544668247911363 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G006082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G006082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G006082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 116363501213729990296191430027925097482637121 : Int) - (Nat.log2 25063694290973776644765473509653828025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G006082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS001G006082P00LogDown_exact : rdn (q11EdgeS001G006082P00LogArgument / pow2z q11EdgeS001G006082P00LogK) = q11EdgeS001G006082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G006082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G006082P00LogK]
  have hBridge8 : pow2z q11EdgeS001G006082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082P00LogArgument = N3.frac (116363501213729990296191430027925097482637121) (25063694290973776644765473509653828025000000) := rfl
  have hInt10 : (25063694290973776644765473509653828025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100254777163895106579061894038615312100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (116363501213729990296191430027925097482637121 : Int) * 1 * (100254777163895106579061894038615312100000000 : Int) = (116363501213729990296191430027925097482637121 : Int) * 25063694290973776644765473509653828025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G006082P00LogArgument / pow2z q11EdgeS001G006082P00LogK) = N3.frac (116363501213729990296191430027925097482637121) (100254777163895106579061894038615312100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100254777163895106579061894038615312100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1276178814143 : Int) * 100254777163895106579061894038615312100000000 ≤ (116363501213729990296191430027925097482637121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32439442206318195705519023397981777532272896 rfl
  have hInt18 : (116363501213729990296191430027925097482637121 : Int) * 1099511627776 < ((1276178814143 : Int)+1) * 100254777163895106579061894038615312100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67815334957576910873542870640633534567727103 rfl
  have hBridge19 : (rdn (q11EdgeS001G006082P00LogArgument / pow2z q11EdgeS001G006082P00LogK)) = N3.frac (1276178814143) 1099511627776 := root129_rdn_cert (1276178814143 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G006082P00LogDown = N3.frac (1276178814143) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1276178814143 : Int) * 1099511627776 = (1276178814143 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G006082P00LogArgument / pow2z q11EdgeS001G006082P00LogK)) = q11EdgeS001G006082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G006082P00LogUp_exact : rup (q11EdgeS001G006082P00LogArgument / pow2z q11EdgeS001G006082P00LogK) = q11EdgeS001G006082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G006082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G006082P00LogK]
  have hBridge8 : pow2z q11EdgeS001G006082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082P00LogArgument = N3.frac (116363501213729990296191430027925097482637121) (25063694290973776644765473509653828025000000) := rfl
  have hInt10 : (25063694290973776644765473509653828025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100254777163895106579061894038615312100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (116363501213729990296191430027925097482637121 : Int) * 1 * (100254777163895106579061894038615312100000000 : Int) = (116363501213729990296191430027925097482637121 : Int) * 25063694290973776644765473509653828025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G006082P00LogArgument / pow2z q11EdgeS001G006082P00LogK) = N3.frac (116363501213729990296191430027925097482637121) (100254777163895106579061894038615312100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100254777163895106579061894038615312100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1276178814144 : Int)-1) * 100254777163895106579061894038615312100000000 < (116363501213729990296191430027925097482637121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32439442206318195705519023397981777532272895 rfl
  have hInt18 : (116363501213729990296191430027925097482637121 : Int) * 1099511627776 ≤ (1276178814144 : Int) * 100254777163895106579061894038615312100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 67815334957576910873542870640633534567727104 rfl
  have hBridge19 : (rup (q11EdgeS001G006082P00LogArgument / pow2z q11EdgeS001G006082P00LogK)) = N3.frac (1276178814144) 1099511627776 := root129_rup_cert (1276178814144 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G006082P00LogUp = N3.frac (19940293971) (17179869184) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1276178814144 : Int) * 17179869184 = (19940293971 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G006082P00LogArgument / pow2z q11EdgeS001G006082P00LogK)) = q11EdgeS001G006082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G006082P00LogY_exact : logCoordinate q11EdgeS001G006082P00LogDown = q11EdgeS001G006082P00LogY := by
  have hBridge1 : q11EdgeS001G006082P00LogDown = N3.frac (1276178814143) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1276178814143 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (176667186367 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G006082P00LogDown - (1 : Rat)) = N3.frac (176667186367) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1276178814143 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2375690441919 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G006082P00LogDown + (1 : Rat)) = N3.frac (2375690441919) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2375690441919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2375690441919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (176667186367 : Int) * 1099511627776 * (2375690441919 : Int) = (176667186367 : Int) * 1099511627776 * (2375690441919 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G006082P00LogDown - (1 : Rat)) / (q11EdgeS001G006082P00LogDown + (1 : Rat))) = N3.frac (176667186367) (2375690441919) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G006082P00LogDown = ((q11EdgeS001G006082P00LogDown - (1 : Rat)) / (q11EdgeS001G006082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G006082P00LogDown = N3.frac (176667186367) (2375690441919) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G006082P00LogY = N3.frac (176667186367) (2375690441919) := rfl
  have hInt23 : (2375690441919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2375690441919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (176667186367 : Int) * 2375690441919 = (176667186367 : Int) * 2375690441919 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G006082P00LogDown = q11EdgeS001G006082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G006082P00LogH0 : Rat := ((105182242559198544255931976138206705187115791699832676862910053135920494570827264110445773788916634594784933996995528006578652 : Rat) / 104988066763888891566520701556811154593442745344782921079581734640710736056627882431964638454055553631392792013725158071994685)
def q11EdgeS001G006082P00LogH1 : Rat := ((6221330993618282408405157456969642864421281523300073799741101451146524589040633628781625395412451103 : Rat) / 18602025610527611595701044773192523865920695979528368871647541963094115154372836366223740586443857085)
def q11EdgeS001G006082P00LogH2 : Rat := ((661804974190292939634213727069492643545404133589685304429425700424900418272 : Rat) / 3295949411021496659310479561331687700944609185731094371162524200231498215485)
def q11EdgeS001G006082P00LogH3 : Rat := ((117301406783229861081581778310572032354741939286205 : Rat) / 817577388959780477533835800300802923416349996873839)
def q11EdgeS001G006082P00LogH4 : Rat := ((2309772499508434053050236 : Rat) / 20694318611359409545476057)
def q11EdgeS001G006082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G006082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G006082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G006082P00LogP1 : Rat := ((31211294738832310658689 : Rat) / 5643905075825293512402561)
def q11EdgeS001G006082P00LogP2 : Rat := ((974144919274261475208535340389531317051198721 : Rat) / 31853664504926512111707888323407906107130519358721)
def q11EdgeS001G006082P00LogP3 : Rat := ((30404324193804983159431979822461650558960833953674507002612544336769 : Rat) / 179779058782990726871480703345364783687887773767150602063410410921718084481)
def q11EdgeS001G006082P00LogP4 : Rat := ((948958323747857406178897691328356871726813449180583712914720642346241779442312423032035841 : Rat) / 1014655942392415177947329714901410392686583417065183756635320470714224462965791074521294941078755841)
def q11EdgeS001G006082P00LogP5 : Rat := ((29618217937362630427752746708886298416754679691208586433414238684606792438699227985383092761521826023371366072449 : Rat) / 5726621823484848630901129175826062977824149746079068422522640071311494693997884496288980279312121107166879564385008622108801)
def q11EdgeS001G006082P00LogP6 : Rat := ((924422929681995039148198638394886306054455197247950123897153044928031616679807946324466923120722041835748401928461483677583774085359361 : Rat) / 32320509976898035212454654191943952929798677687707002021919142754916652196493962759595300497007763708076600008269588607033159256273921679323853039361)
theorem q11EdgeS001G006082P00LogH6_exact : hsum (q11EdgeS001G006082P00LogY ^ 2) 6 0 = q11EdgeS001G006082P00LogH6 := by
  have hBridge1 : q11EdgeS001G006082P00LogY = N3.frac (176667186367) (2375690441919) := rfl
  have hInt2 : (2375690441919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2375690441919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5643905075825293512402561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (176667186367 : Int) * (176667186367 : Int) * (5643905075825293512402561 : Int) = (31211294738832310658689 : Int) * 2375690441919 * 2375690441919 := rfl
  have hBridge6 : (q11EdgeS001G006082P00LogY * q11EdgeS001G006082P00LogY) = N3.frac (31211294738832310658689) (5643905075825293512402561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P00LogY ^ 2) = (q11EdgeS001G006082P00LogY * q11EdgeS001G006082P00LogY) := pow_two q11EdgeS001G006082P00LogY
  have hBridge8 : (q11EdgeS001G006082P00LogY ^ 2) = N3.frac (31211294738832310658689) (5643905075825293512402561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G006082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G006082P00LogH5_exact : hsum (q11EdgeS001G006082P00LogY ^ 2) 5 1 = q11EdgeS001G006082P00LogH5 := by
  have hBridge1 : q11EdgeS001G006082P00LogY = N3.frac (176667186367) (2375690441919) := rfl
  have hInt2 : (2375690441919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2375690441919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5643905075825293512402561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (176667186367 : Int) * (176667186367 : Int) * (5643905075825293512402561 : Int) = (31211294738832310658689 : Int) * 2375690441919 * 2375690441919 := rfl
  have hBridge6 : (q11EdgeS001G006082P00LogY * q11EdgeS001G006082P00LogY) = N3.frac (31211294738832310658689) (5643905075825293512402561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P00LogY ^ 2) = (q11EdgeS001G006082P00LogY * q11EdgeS001G006082P00LogY) := pow_two q11EdgeS001G006082P00LogY
  have hBridge8 : (q11EdgeS001G006082P00LogY ^ 2) = N3.frac (31211294738832310658689) (5643905075825293512402561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G006082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5643905075825293512402561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31211294738832310658689 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5643905075825293512402561 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G006082P00LogY ^ 2) * q11EdgeS001G006082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G006082P00LogY ^ 2) * q11EdgeS001G006082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G006082P00LogY ^ 2) * q11EdgeS001G006082P00LogH6)) = q11EdgeS001G006082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G006082P00LogY ^ 2) 5 0 q11EdgeS001G006082P00LogH6 q11EdgeS001G006082P00LogH5 q11EdgeS001G006082P00LogH6_exact hBridge32
theorem q11EdgeS001G006082P00LogH4_exact : hsum (q11EdgeS001G006082P00LogY ^ 2) 4 2 = q11EdgeS001G006082P00LogH4 := by
  have hBridge1 : q11EdgeS001G006082P00LogY = N3.frac (176667186367) (2375690441919) := rfl
  have hInt2 : (2375690441919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2375690441919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5643905075825293512402561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (176667186367 : Int) * (176667186367 : Int) * (5643905075825293512402561 : Int) = (31211294738832310658689 : Int) * 2375690441919 * 2375690441919 := rfl
  have hBridge6 : (q11EdgeS001G006082P00LogY * q11EdgeS001G006082P00LogY) = N3.frac (31211294738832310658689) (5643905075825293512402561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P00LogY ^ 2) = (q11EdgeS001G006082P00LogY * q11EdgeS001G006082P00LogY) := pow_two q11EdgeS001G006082P00LogY
  have hBridge8 : (q11EdgeS001G006082P00LogY ^ 2) = N3.frac (31211294738832310658689) (5643905075825293512402561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082P00LogH4 = N3.frac (2309772499508434053050236) (20694318611359409545476057) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G006082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5643905075825293512402561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (62082955834078228636428171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31211294738832310658689 : Int) * (1 : Int) * (62082955834078228636428171 : Int) = (31211294738832310658689 : Int) * 5643905075825293512402561 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G006082P00LogY ^ 2) * q11EdgeS001G006082P00LogH5) = N3.frac (31211294738832310658689) (62082955834078228636428171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (62082955834078228636428171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (20694318611359409545476057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 62082955834078228636428171 + (31211294738832310658689 : Int) * 9) * (20694318611359409545476057 : Int) = (2309772499508434053050236 : Int) * 9 * 62082955834078228636428171 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G006082P00LogY ^ 2) * q11EdgeS001G006082P00LogH5)) = N3.frac (2309772499508434053050236) (20694318611359409545476057) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20694318611359409545476057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20694318611359409545476057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2309772499508434053050236 : Int) * 20694318611359409545476057 = (2309772499508434053050236 : Int) * 20694318611359409545476057 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G006082P00LogY ^ 2) * q11EdgeS001G006082P00LogH5)) = q11EdgeS001G006082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G006082P00LogY ^ 2) 4 1 q11EdgeS001G006082P00LogH5 q11EdgeS001G006082P00LogH4 q11EdgeS001G006082P00LogH5_exact hBridge32
theorem q11EdgeS001G006082P00LogH3_exact : hsum (q11EdgeS001G006082P00LogY ^ 2) 3 3 = q11EdgeS001G006082P00LogH3 := by
  have hBridge1 : q11EdgeS001G006082P00LogY = N3.frac (176667186367) (2375690441919) := rfl
  have hInt2 : (2375690441919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2375690441919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5643905075825293512402561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (176667186367 : Int) * (176667186367 : Int) * (5643905075825293512402561 : Int) = (31211294738832310658689 : Int) * 2375690441919 * 2375690441919 := rfl
  have hBridge6 : (q11EdgeS001G006082P00LogY * q11EdgeS001G006082P00LogY) = N3.frac (31211294738832310658689) (5643905075825293512402561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P00LogY ^ 2) = (q11EdgeS001G006082P00LogY * q11EdgeS001G006082P00LogY) := pow_two q11EdgeS001G006082P00LogY
  have hBridge8 : (q11EdgeS001G006082P00LogY ^ 2) = N3.frac (31211294738832310658689) (5643905075825293512402561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082P00LogH3 = N3.frac (117301406783229861081581778310572032354741939286205) (817577388959780477533835800300802923416349996873839) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G006082P00LogH4 = N3.frac (2309772499508434053050236) (20694318611359409545476057) := rfl
  have hInt19 : (5643905075825293512402561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (20694318611359409545476057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (116796769851397211076262257185828989059478570981977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31211294738832310658689 : Int) * (2309772499508434053050236 : Int) * (116796769851397211076262257185828989059478570981977 : Int) = (72090990261807143617074446391863327894766900604 : Int) * 5643905075825293512402561 * 20694318611359409545476057 := rfl
  have hBridge23 : ((q11EdgeS001G006082P00LogY ^ 2) * q11EdgeS001G006082P00LogH4) = N3.frac (72090990261807143617074446391863327894766900604) (116796769851397211076262257185828989059478570981977) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (116796769851397211076262257185828989059478570981977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (817577388959780477533835800300802923416349996873839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 116796769851397211076262257185828989059478570981977 + (72090990261807143617074446391863327894766900604 : Int) * 7) * (817577388959780477533835800300802923416349996873839 : Int) = (117301406783229861081581778310572032354741939286205 : Int) * 7 * 116796769851397211076262257185828989059478570981977 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G006082P00LogY ^ 2) * q11EdgeS001G006082P00LogH4)) = N3.frac (117301406783229861081581778310572032354741939286205) (817577388959780477533835800300802923416349996873839) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (817577388959780477533835800300802923416349996873839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (817577388959780477533835800300802923416349996873839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (117301406783229861081581778310572032354741939286205 : Int) * 817577388959780477533835800300802923416349996873839 = (117301406783229861081581778310572032354741939286205 : Int) * 817577388959780477533835800300802923416349996873839 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G006082P00LogY ^ 2) * q11EdgeS001G006082P00LogH4)) = q11EdgeS001G006082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G006082P00LogY ^ 2) 3 2 q11EdgeS001G006082P00LogH4 q11EdgeS001G006082P00LogH3 q11EdgeS001G006082P00LogH4_exact hBridge32
theorem q11EdgeS001G006082P00LogH2_exact : hsum (q11EdgeS001G006082P00LogY ^ 2) 2 4 = q11EdgeS001G006082P00LogH2 := by
  have hBridge1 : q11EdgeS001G006082P00LogY = N3.frac (176667186367) (2375690441919) := rfl
  have hInt2 : (2375690441919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2375690441919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5643905075825293512402561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (176667186367 : Int) * (176667186367 : Int) * (5643905075825293512402561 : Int) = (31211294738832310658689 : Int) * 2375690441919 * 2375690441919 := rfl
  have hBridge6 : (q11EdgeS001G006082P00LogY * q11EdgeS001G006082P00LogY) = N3.frac (31211294738832310658689) (5643905075825293512402561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P00LogY ^ 2) = (q11EdgeS001G006082P00LogY * q11EdgeS001G006082P00LogY) := pow_two q11EdgeS001G006082P00LogY
  have hBridge8 : (q11EdgeS001G006082P00LogY ^ 2) = N3.frac (31211294738832310658689) (5643905075825293512402561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082P00LogH2 = N3.frac (661804974190292939634213727069492643545404133589685304429425700424900418272) (3295949411021496659310479561331687700944609185731094371162524200231498215485) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G006082P00LogH3 = N3.frac (117301406783229861081581778310572032354741939286205) (817577388959780477533835800300802923416349996873839) := rfl
  have hInt19 : (5643905075825293512402561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (817577388959780477533835800300802923416349996873839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (659189882204299331862095912266337540188921837146218874232504840046299643097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31211294738832310658689 : Int) * (117301406783229861081581778310572032354741939286205 : Int) * (659189882204299331862095912266337540188921837146218874232504840046299643097 : Int) = (523018397198721554423562960631020671296459288693286039384172075720155035 : Int) * 5643905075825293512402561 * 817577388959780477533835800300802923416349996873839 := rfl
  have hBridge23 : ((q11EdgeS001G006082P00LogY ^ 2) * q11EdgeS001G006082P00LogH3) = N3.frac (523018397198721554423562960631020671296459288693286039384172075720155035) (659189882204299331862095912266337540188921837146218874232504840046299643097) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (659189882204299331862095912266337540188921837146218874232504840046299643097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3295949411021496659310479561331687700944609185731094371162524200231498215485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 659189882204299331862095912266337540188921837146218874232504840046299643097 + (523018397198721554423562960631020671296459288693286039384172075720155035 : Int) * 5) * (3295949411021496659310479561331687700944609185731094371162524200231498215485 : Int) = (661804974190292939634213727069492643545404133589685304429425700424900418272 : Int) * 5 * 659189882204299331862095912266337540188921837146218874232504840046299643097 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G006082P00LogY ^ 2) * q11EdgeS001G006082P00LogH3)) = N3.frac (661804974190292939634213727069492643545404133589685304429425700424900418272) (3295949411021496659310479561331687700944609185731094371162524200231498215485) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3295949411021496659310479561331687700944609185731094371162524200231498215485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3295949411021496659310479561331687700944609185731094371162524200231498215485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (661804974190292939634213727069492643545404133589685304429425700424900418272 : Int) * 3295949411021496659310479561331687700944609185731094371162524200231498215485 = (661804974190292939634213727069492643545404133589685304429425700424900418272 : Int) * 3295949411021496659310479561331687700944609185731094371162524200231498215485 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G006082P00LogY ^ 2) * q11EdgeS001G006082P00LogH3)) = q11EdgeS001G006082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G006082P00LogY ^ 2) 2 3 q11EdgeS001G006082P00LogH3 q11EdgeS001G006082P00LogH2 q11EdgeS001G006082P00LogH3_exact hBridge32
theorem q11EdgeS001G006082P00LogH1_exact : hsum (q11EdgeS001G006082P00LogY ^ 2) 1 5 = q11EdgeS001G006082P00LogH1 := by
  have hBridge1 : q11EdgeS001G006082P00LogY = N3.frac (176667186367) (2375690441919) := rfl
  have hInt2 : (2375690441919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2375690441919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5643905075825293512402561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (176667186367 : Int) * (176667186367 : Int) * (5643905075825293512402561 : Int) = (31211294738832310658689 : Int) * 2375690441919 * 2375690441919 := rfl
  have hBridge6 : (q11EdgeS001G006082P00LogY * q11EdgeS001G006082P00LogY) = N3.frac (31211294738832310658689) (5643905075825293512402561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P00LogY ^ 2) = (q11EdgeS001G006082P00LogY * q11EdgeS001G006082P00LogY) := pow_two q11EdgeS001G006082P00LogY
  have hBridge8 : (q11EdgeS001G006082P00LogY ^ 2) = N3.frac (31211294738832310658689) (5643905075825293512402561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082P00LogH1 = N3.frac (6221330993618282408405157456969642864421281523300073799741101451146524589040633628781625395412451103) (18602025610527611595701044773192523865920695979528368871647541963094115154372836366223740586443857085) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G006082P00LogH2 = N3.frac (661804974190292939634213727069492643545404133589685304429425700424900418272) (3295949411021496659310479561331687700944609185731094371162524200231498215485) := rfl
  have hInt19 : (5643905075825293512402561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3295949411021496659310479561331687700944609185731094371162524200231498215485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (18602025610527611595701044773192523865920695979528368871647541963094115154372836366223740586443857085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31211294738832310658689 : Int) * (661804974190292939634213727069492643545404133589685304429425700424900418272 : Int) * (18602025610527611595701044773192523865920695979528368871647541963094115154372836366223740586443857085 : Int) = (20655790109078543171475865905468242447716196790617509191920796781819537583021506707045199931165408 : Int) * 5643905075825293512402561 * 3295949411021496659310479561331687700944609185731094371162524200231498215485 := rfl
  have hBridge23 : ((q11EdgeS001G006082P00LogY ^ 2) * q11EdgeS001G006082P00LogH2) = N3.frac (20655790109078543171475865905468242447716196790617509191920796781819537583021506707045199931165408) (18602025610527611595701044773192523865920695979528368871647541963094115154372836366223740586443857085) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18602025610527611595701044773192523865920695979528368871647541963094115154372836366223740586443857085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18602025610527611595701044773192523865920695979528368871647541963094115154372836366223740586443857085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 18602025610527611595701044773192523865920695979528368871647541963094115154372836366223740586443857085 + (20655790109078543171475865905468242447716196790617509191920796781819537583021506707045199931165408 : Int) * 3) * (18602025610527611595701044773192523865920695979528368871647541963094115154372836366223740586443857085 : Int) = (6221330993618282408405157456969642864421281523300073799741101451146524589040633628781625395412451103 : Int) * 3 * 18602025610527611595701044773192523865920695979528368871647541963094115154372836366223740586443857085 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G006082P00LogY ^ 2) * q11EdgeS001G006082P00LogH2)) = N3.frac (6221330993618282408405157456969642864421281523300073799741101451146524589040633628781625395412451103) (18602025610527611595701044773192523865920695979528368871647541963094115154372836366223740586443857085) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18602025610527611595701044773192523865920695979528368871647541963094115154372836366223740586443857085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18602025610527611595701044773192523865920695979528368871647541963094115154372836366223740586443857085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6221330993618282408405157456969642864421281523300073799741101451146524589040633628781625395412451103 : Int) * 18602025610527611595701044773192523865920695979528368871647541963094115154372836366223740586443857085 = (6221330993618282408405157456969642864421281523300073799741101451146524589040633628781625395412451103 : Int) * 18602025610527611595701044773192523865920695979528368871647541963094115154372836366223740586443857085 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G006082P00LogY ^ 2) * q11EdgeS001G006082P00LogH2)) = q11EdgeS001G006082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G006082P00LogY ^ 2) 1 4 q11EdgeS001G006082P00LogH2 q11EdgeS001G006082P00LogH1 q11EdgeS001G006082P00LogH2_exact hBridge32
theorem q11EdgeS001G006082P00LogH0_exact : hsum (q11EdgeS001G006082P00LogY ^ 2) 0 6 = q11EdgeS001G006082P00LogH0 := by
  have hBridge1 : q11EdgeS001G006082P00LogY = N3.frac (176667186367) (2375690441919) := rfl
  have hInt2 : (2375690441919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2375690441919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5643905075825293512402561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (176667186367 : Int) * (176667186367 : Int) * (5643905075825293512402561 : Int) = (31211294738832310658689 : Int) * 2375690441919 * 2375690441919 := rfl
  have hBridge6 : (q11EdgeS001G006082P00LogY * q11EdgeS001G006082P00LogY) = N3.frac (31211294738832310658689) (5643905075825293512402561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P00LogY ^ 2) = (q11EdgeS001G006082P00LogY * q11EdgeS001G006082P00LogY) := pow_two q11EdgeS001G006082P00LogY
  have hBridge8 : (q11EdgeS001G006082P00LogY ^ 2) = N3.frac (31211294738832310658689) (5643905075825293512402561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082P00LogH0 = N3.frac (105182242559198544255931976138206705187115791699832676862910053135920494570827264110445773788916634594784933996995528006578652) (104988066763888891566520701556811154593442745344782921079581734640710736056627882431964638454055553631392792013725158071994685) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G006082P00LogH1 = N3.frac (6221330993618282408405157456969642864421281523300073799741101451146524589040633628781625395412451103) (18602025610527611595701044773192523865920695979528368871647541963094115154372836366223740586443857085) := rfl
  have hInt19 : (5643905075825293512402561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18602025610527611595701044773192523865920695979528368871647541963094115154372836366223740586443857085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (104988066763888891566520701556811154593442745344782921079581734640710736056627882431964638454055553631392792013725158071994685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31211294738832310658689 : Int) * (6221330993618282408405157456969642864421281523300073799741101451146524589040633628781625395412451103 : Int) * (104988066763888891566520701556811154593442745344782921079581734640710736056627882431964638454055553631392792013725158071994685 : Int) = (194175795309652689411274581395550593673046355049755783328318495209758514199381678481135334861080963392141983270369934583967 : Int) * 5643905075825293512402561 * 18602025610527611595701044773192523865920695979528368871647541963094115154372836366223740586443857085 := rfl
  have hBridge23 : ((q11EdgeS001G006082P00LogY ^ 2) * q11EdgeS001G006082P00LogH1) = N3.frac (194175795309652689411274581395550593673046355049755783328318495209758514199381678481135334861080963392141983270369934583967) (104988066763888891566520701556811154593442745344782921079581734640710736056627882431964638454055553631392792013725158071994685) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (104988066763888891566520701556811154593442745344782921079581734640710736056627882431964638454055553631392792013725158071994685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (104988066763888891566520701556811154593442745344782921079581734640710736056627882431964638454055553631392792013725158071994685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 104988066763888891566520701556811154593442745344782921079581734640710736056627882431964638454055553631392792013725158071994685 + (194175795309652689411274581395550593673046355049755783328318495209758514199381678481135334861080963392141983270369934583967 : Int) * 1) * (104988066763888891566520701556811154593442745344782921079581734640710736056627882431964638454055553631392792013725158071994685 : Int) = (105182242559198544255931976138206705187115791699832676862910053135920494570827264110445773788916634594784933996995528006578652 : Int) * 1 * 104988066763888891566520701556811154593442745344782921079581734640710736056627882431964638454055553631392792013725158071994685 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G006082P00LogY ^ 2) * q11EdgeS001G006082P00LogH1)) = N3.frac (105182242559198544255931976138206705187115791699832676862910053135920494570827264110445773788916634594784933996995528006578652) (104988066763888891566520701556811154593442745344782921079581734640710736056627882431964638454055553631392792013725158071994685) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (104988066763888891566520701556811154593442745344782921079581734640710736056627882431964638454055553631392792013725158071994685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (104988066763888891566520701556811154593442745344782921079581734640710736056627882431964638454055553631392792013725158071994685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (105182242559198544255931976138206705187115791699832676862910053135920494570827264110445773788916634594784933996995528006578652 : Int) * 104988066763888891566520701556811154593442745344782921079581734640710736056627882431964638454055553631392792013725158071994685 = (105182242559198544255931976138206705187115791699832676862910053135920494570827264110445773788916634594784933996995528006578652 : Int) * 104988066763888891566520701556811154593442745344782921079581734640710736056627882431964638454055553631392792013725158071994685 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G006082P00LogY ^ 2) * q11EdgeS001G006082P00LogH1)) = q11EdgeS001G006082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G006082P00LogY ^ 2) 0 5 q11EdgeS001G006082P00LogH1 q11EdgeS001G006082P00LogH0 q11EdgeS001G006082P00LogH1_exact hBridge32
theorem q11EdgeS001G006082P00LogP0_exact : (q11EdgeS001G006082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G006082P00LogP0 := by
  have hBridge1 : q11EdgeS001G006082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G006082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G006082P00LogP1_exact : (q11EdgeS001G006082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G006082P00LogP1 := by
  have hBridge1 : q11EdgeS001G006082P00LogP1 = N3.frac (31211294738832310658689) (5643905075825293512402561) := rfl
  have hBridge2 : q11EdgeS001G006082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G006082P00LogY = N3.frac (176667186367) (2375690441919) := rfl
  have hInt4 : (2375690441919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2375690441919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5643905075825293512402561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (176667186367 : Int) * (176667186367 : Int) * (5643905075825293512402561 : Int) = (31211294738832310658689 : Int) * 2375690441919 * 2375690441919 := rfl
  have hBridge8 : (q11EdgeS001G006082P00LogY * q11EdgeS001G006082P00LogY) = N3.frac (31211294738832310658689) (5643905075825293512402561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082P00LogY ^ 2) = (q11EdgeS001G006082P00LogY * q11EdgeS001G006082P00LogY) := pow_two q11EdgeS001G006082P00LogY
  have hBridge10 : (q11EdgeS001G006082P00LogY ^ 2) = N3.frac (31211294738832310658689) (5643905075825293512402561) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5643905075825293512402561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5643905075825293512402561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (31211294738832310658689 : Int) * (5643905075825293512402561 : Int) = (31211294738832310658689 : Int) * 1 * 5643905075825293512402561 := rfl
  have hBridge15 : (q11EdgeS001G006082P00LogP0 * (q11EdgeS001G006082P00LogY ^ 2)) = N3.frac (31211294738832310658689) (5643905075825293512402561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5643905075825293512402561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5643905075825293512402561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31211294738832310658689 : Int) * 5643905075825293512402561 = (31211294738832310658689 : Int) * 5643905075825293512402561 := rfl
  have hBridge19 : (q11EdgeS001G006082P00LogP0 * (q11EdgeS001G006082P00LogY ^ 2)) = q11EdgeS001G006082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082P00LogY ^ 2) 0 q11EdgeS001G006082P00LogP0 q11EdgeS001G006082P00LogP1 q11EdgeS001G006082P00LogP0_exact hBridge19
theorem q11EdgeS001G006082P00LogP2_exact : (q11EdgeS001G006082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G006082P00LogP2 := by
  have hBridge1 : q11EdgeS001G006082P00LogP2 = N3.frac (974144919274261475208535340389531317051198721) (31853664504926512111707888323407906107130519358721) := rfl
  have hBridge2 : q11EdgeS001G006082P00LogP1 = N3.frac (31211294738832310658689) (5643905075825293512402561) := rfl
  have hBridge3 : q11EdgeS001G006082P00LogY = N3.frac (176667186367) (2375690441919) := rfl
  have hInt4 : (2375690441919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2375690441919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5643905075825293512402561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (176667186367 : Int) * (176667186367 : Int) * (5643905075825293512402561 : Int) = (31211294738832310658689 : Int) * 2375690441919 * 2375690441919 := rfl
  have hBridge8 : (q11EdgeS001G006082P00LogY * q11EdgeS001G006082P00LogY) = N3.frac (31211294738832310658689) (5643905075825293512402561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082P00LogY ^ 2) = (q11EdgeS001G006082P00LogY * q11EdgeS001G006082P00LogY) := pow_two q11EdgeS001G006082P00LogY
  have hBridge10 : (q11EdgeS001G006082P00LogY ^ 2) = N3.frac (31211294738832310658689) (5643905075825293512402561) := hBridge9.trans hBridge8
  have hInt11 : (5643905075825293512402561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5643905075825293512402561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (31853664504926512111707888323407906107130519358721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31211294738832310658689 : Int) * (31211294738832310658689 : Int) * (31853664504926512111707888323407906107130519358721 : Int) = (974144919274261475208535340389531317051198721 : Int) * 5643905075825293512402561 * 5643905075825293512402561 := rfl
  have hBridge15 : (q11EdgeS001G006082P00LogP1 * (q11EdgeS001G006082P00LogY ^ 2)) = N3.frac (974144919274261475208535340389531317051198721) (31853664504926512111707888323407906107130519358721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (31853664504926512111707888323407906107130519358721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (31853664504926512111707888323407906107130519358721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (974144919274261475208535340389531317051198721 : Int) * 31853664504926512111707888323407906107130519358721 = (974144919274261475208535340389531317051198721 : Int) * 31853664504926512111707888323407906107130519358721 := rfl
  have hBridge19 : (q11EdgeS001G006082P00LogP1 * (q11EdgeS001G006082P00LogY ^ 2)) = q11EdgeS001G006082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082P00LogY ^ 2) 1 q11EdgeS001G006082P00LogP1 q11EdgeS001G006082P00LogP2 q11EdgeS001G006082P00LogP1_exact hBridge19
theorem q11EdgeS001G006082P00LogP3_exact : (q11EdgeS001G006082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G006082P00LogP3 := by
  have hBridge1 : q11EdgeS001G006082P00LogP3 = N3.frac (30404324193804983159431979822461650558960833953674507002612544336769) (179779058782990726871480703345364783687887773767150602063410410921718084481) := rfl
  have hBridge2 : q11EdgeS001G006082P00LogP2 = N3.frac (974144919274261475208535340389531317051198721) (31853664504926512111707888323407906107130519358721) := rfl
  have hBridge3 : q11EdgeS001G006082P00LogY = N3.frac (176667186367) (2375690441919) := rfl
  have hInt4 : (2375690441919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2375690441919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5643905075825293512402561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (176667186367 : Int) * (176667186367 : Int) * (5643905075825293512402561 : Int) = (31211294738832310658689 : Int) * 2375690441919 * 2375690441919 := rfl
  have hBridge8 : (q11EdgeS001G006082P00LogY * q11EdgeS001G006082P00LogY) = N3.frac (31211294738832310658689) (5643905075825293512402561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082P00LogY ^ 2) = (q11EdgeS001G006082P00LogY * q11EdgeS001G006082P00LogY) := pow_two q11EdgeS001G006082P00LogY
  have hBridge10 : (q11EdgeS001G006082P00LogY ^ 2) = N3.frac (31211294738832310658689) (5643905075825293512402561) := hBridge9.trans hBridge8
  have hInt11 : (31853664504926512111707888323407906107130519358721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5643905075825293512402561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (179779058782990726871480703345364783687887773767150602063410410921718084481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (974144919274261475208535340389531317051198721 : Int) * (31211294738832310658689 : Int) * (179779058782990726871480703345364783687887773767150602063410410921718084481 : Int) = (30404324193804983159431979822461650558960833953674507002612544336769 : Int) * 31853664504926512111707888323407906107130519358721 * 5643905075825293512402561 := rfl
  have hBridge15 : (q11EdgeS001G006082P00LogP2 * (q11EdgeS001G006082P00LogY ^ 2)) = N3.frac (30404324193804983159431979822461650558960833953674507002612544336769) (179779058782990726871480703345364783687887773767150602063410410921718084481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (179779058782990726871480703345364783687887773767150602063410410921718084481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (179779058782990726871480703345364783687887773767150602063410410921718084481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30404324193804983159431979822461650558960833953674507002612544336769 : Int) * 179779058782990726871480703345364783687887773767150602063410410921718084481 = (30404324193804983159431979822461650558960833953674507002612544336769 : Int) * 179779058782990726871480703345364783687887773767150602063410410921718084481 := rfl
  have hBridge19 : (q11EdgeS001G006082P00LogP2 * (q11EdgeS001G006082P00LogY ^ 2)) = q11EdgeS001G006082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082P00LogY ^ 2) 2 q11EdgeS001G006082P00LogP2 q11EdgeS001G006082P00LogP3 q11EdgeS001G006082P00LogP2_exact hBridge19
theorem q11EdgeS001G006082P00LogP4_exact : (q11EdgeS001G006082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G006082P00LogP4 := by
  have hBridge1 : q11EdgeS001G006082P00LogP4 = N3.frac (948958323747857406178897691328356871726813449180583712914720642346241779442312423032035841) (1014655942392415177947329714901410392686583417065183756635320470714224462965791074521294941078755841) := rfl
  have hBridge2 : q11EdgeS001G006082P00LogP3 = N3.frac (30404324193804983159431979822461650558960833953674507002612544336769) (179779058782990726871480703345364783687887773767150602063410410921718084481) := rfl
  have hBridge3 : q11EdgeS001G006082P00LogY = N3.frac (176667186367) (2375690441919) := rfl
  have hInt4 : (2375690441919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2375690441919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5643905075825293512402561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (176667186367 : Int) * (176667186367 : Int) * (5643905075825293512402561 : Int) = (31211294738832310658689 : Int) * 2375690441919 * 2375690441919 := rfl
  have hBridge8 : (q11EdgeS001G006082P00LogY * q11EdgeS001G006082P00LogY) = N3.frac (31211294738832310658689) (5643905075825293512402561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082P00LogY ^ 2) = (q11EdgeS001G006082P00LogY * q11EdgeS001G006082P00LogY) := pow_two q11EdgeS001G006082P00LogY
  have hBridge10 : (q11EdgeS001G006082P00LogY ^ 2) = N3.frac (31211294738832310658689) (5643905075825293512402561) := hBridge9.trans hBridge8
  have hInt11 : (179779058782990726871480703345364783687887773767150602063410410921718084481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5643905075825293512402561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1014655942392415177947329714901410392686583417065183756635320470714224462965791074521294941078755841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30404324193804983159431979822461650558960833953674507002612544336769 : Int) * (31211294738832310658689 : Int) * (1014655942392415177947329714901410392686583417065183756635320470714224462965791074521294941078755841 : Int) = (948958323747857406178897691328356871726813449180583712914720642346241779442312423032035841 : Int) * 179779058782990726871480703345364783687887773767150602063410410921718084481 * 5643905075825293512402561 := rfl
  have hBridge15 : (q11EdgeS001G006082P00LogP3 * (q11EdgeS001G006082P00LogY ^ 2)) = N3.frac (948958323747857406178897691328356871726813449180583712914720642346241779442312423032035841) (1014655942392415177947329714901410392686583417065183756635320470714224462965791074521294941078755841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1014655942392415177947329714901410392686583417065183756635320470714224462965791074521294941078755841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1014655942392415177947329714901410392686583417065183756635320470714224462965791074521294941078755841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (948958323747857406178897691328356871726813449180583712914720642346241779442312423032035841 : Int) * 1014655942392415177947329714901410392686583417065183756635320470714224462965791074521294941078755841 = (948958323747857406178897691328356871726813449180583712914720642346241779442312423032035841 : Int) * 1014655942392415177947329714901410392686583417065183756635320470714224462965791074521294941078755841 := rfl
  have hBridge19 : (q11EdgeS001G006082P00LogP3 * (q11EdgeS001G006082P00LogY ^ 2)) = q11EdgeS001G006082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082P00LogY ^ 2) 3 q11EdgeS001G006082P00LogP3 q11EdgeS001G006082P00LogP4 q11EdgeS001G006082P00LogP3_exact hBridge19
theorem q11EdgeS001G006082P00LogP5_exact : (q11EdgeS001G006082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G006082P00LogP5 := by
  have hBridge1 : q11EdgeS001G006082P00LogP5 = N3.frac (29618217937362630427752746708886298416754679691208586433414238684606792438699227985383092761521826023371366072449) (5726621823484848630901129175826062977824149746079068422522640071311494693997884496288980279312121107166879564385008622108801) := rfl
  have hBridge2 : q11EdgeS001G006082P00LogP4 = N3.frac (948958323747857406178897691328356871726813449180583712914720642346241779442312423032035841) (1014655942392415177947329714901410392686583417065183756635320470714224462965791074521294941078755841) := rfl
  have hBridge3 : q11EdgeS001G006082P00LogY = N3.frac (176667186367) (2375690441919) := rfl
  have hInt4 : (2375690441919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2375690441919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5643905075825293512402561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (176667186367 : Int) * (176667186367 : Int) * (5643905075825293512402561 : Int) = (31211294738832310658689 : Int) * 2375690441919 * 2375690441919 := rfl
  have hBridge8 : (q11EdgeS001G006082P00LogY * q11EdgeS001G006082P00LogY) = N3.frac (31211294738832310658689) (5643905075825293512402561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082P00LogY ^ 2) = (q11EdgeS001G006082P00LogY * q11EdgeS001G006082P00LogY) := pow_two q11EdgeS001G006082P00LogY
  have hBridge10 : (q11EdgeS001G006082P00LogY ^ 2) = N3.frac (31211294738832310658689) (5643905075825293512402561) := hBridge9.trans hBridge8
  have hInt11 : (1014655942392415177947329714901410392686583417065183756635320470714224462965791074521294941078755841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5643905075825293512402561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5726621823484848630901129175826062977824149746079068422522640071311494693997884496288980279312121107166879564385008622108801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (948958323747857406178897691328356871726813449180583712914720642346241779442312423032035841 : Int) * (31211294738832310658689 : Int) * (5726621823484848630901129175826062977824149746079068422522640071311494693997884496288980279312121107166879564385008622108801 : Int) = (29618217937362630427752746708886298416754679691208586433414238684606792438699227985383092761521826023371366072449 : Int) * 1014655942392415177947329714901410392686583417065183756635320470714224462965791074521294941078755841 * 5643905075825293512402561 := rfl
  have hBridge15 : (q11EdgeS001G006082P00LogP4 * (q11EdgeS001G006082P00LogY ^ 2)) = N3.frac (29618217937362630427752746708886298416754679691208586433414238684606792438699227985383092761521826023371366072449) (5726621823484848630901129175826062977824149746079068422522640071311494693997884496288980279312121107166879564385008622108801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5726621823484848630901129175826062977824149746079068422522640071311494693997884496288980279312121107166879564385008622108801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5726621823484848630901129175826062977824149746079068422522640071311494693997884496288980279312121107166879564385008622108801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29618217937362630427752746708886298416754679691208586433414238684606792438699227985383092761521826023371366072449 : Int) * 5726621823484848630901129175826062977824149746079068422522640071311494693997884496288980279312121107166879564385008622108801 = (29618217937362630427752746708886298416754679691208586433414238684606792438699227985383092761521826023371366072449 : Int) * 5726621823484848630901129175826062977824149746079068422522640071311494693997884496288980279312121107166879564385008622108801 := rfl
  have hBridge19 : (q11EdgeS001G006082P00LogP4 * (q11EdgeS001G006082P00LogY ^ 2)) = q11EdgeS001G006082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082P00LogY ^ 2) 4 q11EdgeS001G006082P00LogP4 q11EdgeS001G006082P00LogP5 q11EdgeS001G006082P00LogP4_exact hBridge19
theorem q11EdgeS001G006082P00LogP6_exact : (q11EdgeS001G006082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G006082P00LogP6 := by
  have hBridge1 : q11EdgeS001G006082P00LogP6 = N3.frac (924422929681995039148198638394886306054455197247950123897153044928031616679807946324466923120722041835748401928461483677583774085359361) (32320509976898035212454654191943952929798677687707002021919142754916652196493962759595300497007763708076600008269588607033159256273921679323853039361) := rfl
  have hBridge2 : q11EdgeS001G006082P00LogP5 = N3.frac (29618217937362630427752746708886298416754679691208586433414238684606792438699227985383092761521826023371366072449) (5726621823484848630901129175826062977824149746079068422522640071311494693997884496288980279312121107166879564385008622108801) := rfl
  have hBridge3 : q11EdgeS001G006082P00LogY = N3.frac (176667186367) (2375690441919) := rfl
  have hInt4 : (2375690441919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2375690441919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5643905075825293512402561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (176667186367 : Int) * (176667186367 : Int) * (5643905075825293512402561 : Int) = (31211294738832310658689 : Int) * 2375690441919 * 2375690441919 := rfl
  have hBridge8 : (q11EdgeS001G006082P00LogY * q11EdgeS001G006082P00LogY) = N3.frac (31211294738832310658689) (5643905075825293512402561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082P00LogY ^ 2) = (q11EdgeS001G006082P00LogY * q11EdgeS001G006082P00LogY) := pow_two q11EdgeS001G006082P00LogY
  have hBridge10 : (q11EdgeS001G006082P00LogY ^ 2) = N3.frac (31211294738832310658689) (5643905075825293512402561) := hBridge9.trans hBridge8
  have hInt11 : (5726621823484848630901129175826062977824149746079068422522640071311494693997884496288980279312121107166879564385008622108801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5643905075825293512402561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32320509976898035212454654191943952929798677687707002021919142754916652196493962759595300497007763708076600008269588607033159256273921679323853039361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29618217937362630427752746708886298416754679691208586433414238684606792438699227985383092761521826023371366072449 : Int) * (31211294738832310658689 : Int) * (32320509976898035212454654191943952929798677687707002021919142754916652196493962759595300497007763708076600008269588607033159256273921679323853039361 : Int) = (924422929681995039148198638394886306054455197247950123897153044928031616679807946324466923120722041835748401928461483677583774085359361 : Int) * 5726621823484848630901129175826062977824149746079068422522640071311494693997884496288980279312121107166879564385008622108801 * 5643905075825293512402561 := rfl
  have hBridge15 : (q11EdgeS001G006082P00LogP5 * (q11EdgeS001G006082P00LogY ^ 2)) = N3.frac (924422929681995039148198638394886306054455197247950123897153044928031616679807946324466923120722041835748401928461483677583774085359361) (32320509976898035212454654191943952929798677687707002021919142754916652196493962759595300497007763708076600008269588607033159256273921679323853039361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32320509976898035212454654191943952929798677687707002021919142754916652196493962759595300497007763708076600008269588607033159256273921679323853039361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (32320509976898035212454654191943952929798677687707002021919142754916652196493962759595300497007763708076600008269588607033159256273921679323853039361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (924422929681995039148198638394886306054455197247950123897153044928031616679807946324466923120722041835748401928461483677583774085359361 : Int) * 32320509976898035212454654191943952929798677687707002021919142754916652196493962759595300497007763708076600008269588607033159256273921679323853039361 = (924422929681995039148198638394886306054455197247950123897153044928031616679807946324466923120722041835748401928461483677583774085359361 : Int) * 32320509976898035212454654191943952929798677687707002021919142754916652196493962759595300497007763708076600008269588607033159256273921679323853039361 := rfl
  have hBridge19 : (q11EdgeS001G006082P00LogP5 * (q11EdgeS001G006082P00LogY ^ 2)) = q11EdgeS001G006082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082P00LogY ^ 2) 5 q11EdgeS001G006082P00LogP5 q11EdgeS001G006082P00LogP6 q11EdgeS001G006082P00LogP5_exact hBridge19
def q11EdgeS001G006082P00LogPositive : QI := ⟨((844039312839 : Rat) / 549755813888), ((105504914105 : Rat) / 68719476736)⟩
theorem q11EdgeS001G006082P00LogPositive_exact : logPos q11EdgeS001G006082P00LogArgument q11EdgeS001G006082P00LogK = q11EdgeS001G006082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G006082P00LogArgument q11EdgeS001G006082P00LogK q11EdgeS001G006082P00LogDown q11EdgeS001G006082P00LogUp q11EdgeS001G006082P00LogY q11EdgeS001G006082P00LogH0 q11EdgeS001G006082P00LogP6 q11EdgeS001G006082P00LogPositive
    q11EdgeS001G006082P00LogDown_exact q11EdgeS001G006082P00LogUp_exact q11EdgeS001G006082P00LogY_exact q11EdgeS001G006082P00LogH0_exact q11EdgeS001G006082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G006082P00LogDown = N3.frac (1276178814143) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G006082P00LogUp = N3.frac (19940293971) (17179869184) := rfl
  have hBridge6 : q11EdgeS001G006082P00LogY = N3.frac (176667186367) (2375690441919) := rfl
  have hBridge7 : q11EdgeS001G006082P00LogH0 = N3.frac (105182242559198544255931976138206705187115791699832676862910053135920494570827264110445773788916634594784933996995528006578652) (104988066763888891566520701556811154593442745344782921079581734640710736056627882431964638454055553631392792013725158071994685) := rfl
  have hBridge8 : q11EdgeS001G006082P00LogP6 = N3.frac (924422929681995039148198638394886306054455197247950123897153044928031616679807946324466923120722041835748401928461483677583774085359361) (32320509976898035212454654191943952929798677687707002021919142754916652196493962759595300497007763708076600008269588607033159256273921679323853039361) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1276178814143 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1276178814142 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G006082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2375690441919 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2375690441918 rfl
  have hInt15 : (0 : Int) * 2375690441919 ≤ (176667186367 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 176667186367 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G006082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2375690441919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (104988066763888891566520701556811154593442745344782921079581734640710736056627882431964638454055553631392792013725158071994685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (249419146726524677036682637666762603140524622467771917800675231736270679230618061423731248380296299184339747290557974693465183225469200515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (176667186367 : Int) * (105182242559198544255931976138206705187115791699832676862910053135920494570827264110445773788916634594784933996995528006578652 : Int) * (249419146726524677036682637666762603140524622467771917800675231736270679230618061423731248380296299184339747290557974693465183225469200515 : Int) = (18582250848704928248217831773683160934461211179443091246056219267321538796439151949964853989414058802983309460731003164403798714927637284 : Int) * 2375690441919 * 104988066763888891566520701556811154593442745344782921079581734640710736056627882431964638454055553631392792013725158071994685 := rfl
  have hBridge21 : (q11EdgeS001G006082P00LogY * q11EdgeS001G006082P00LogH0) = N3.frac (18582250848704928248217831773683160934461211179443091246056219267321538796439151949964853989414058802983309460731003164403798714927637284) (249419146726524677036682637666762603140524622467771917800675231736270679230618061423731248380296299184339747290557974693465183225469200515) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (249419146726524677036682637666762603140524622467771917800675231736270679230618061423731248380296299184339747290557974693465183225469200515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (249419146726524677036682637666762603140524622467771917800675231736270679230618061423731248380296299184339747290557974693465183225469200515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (18582250848704928248217831773683160934461211179443091246056219267321538796439151949964853989414058802983309460731003164403798714927637284 : Int) * (249419146726524677036682637666762603140524622467771917800675231736270679230618061423731248380296299184339747290557974693465183225469200515 : Int) = (37164501697409856496435663547366321868922422358886182492112438534643077592878303899929707978828117605966618921462006328807597429855274568 : Int) * 1 * 249419146726524677036682637666762603140524622467771917800675231736270679230618061423731248380296299184339747290557974693465183225469200515 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G006082P00LogY * q11EdgeS001G006082P00LogH0)) = N3.frac (37164501697409856496435663547366321868922422358886182492112438534643077592878303899929707978828117605966618921462006328807597429855274568) (249419146726524677036682637666762603140524622467771917800675231736270679230618061423731248380296299184339747290557974693465183225469200515) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2375690441919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (32320509976898035212454654191943952929798677687707002021919142754916652196493962759595300497007763708076600008269588607033159256273921679323853039361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (76783526630064341754679220470007655385473155379610492707243714775913588566700764410758488195331974500814427983148978012330933745024098367668079032197345391373759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (176667186367 : Int) * (924422929681995039148198638394886306054455197247950123897153044928031616679807946324466923120722041835748401928461483677583774085359361 : Int) * (76783526630064341754679220470007655385473155379610492707243714775913588566700764410758488195331974500814427983148978012330933745024098367668079032197345391373759 : Int) = (163315198000057153625564269781645020771498636782855350047259077329022085726439936219072130558895662204600933726417927138449021156593407195955031487 : Int) * 2375690441919 * 32320509976898035212454654191943952929798677687707002021919142754916652196493962759595300497007763708076600008269588607033159256273921679323853039361 := rfl
  have hBridge31 : (q11EdgeS001G006082P00LogY * q11EdgeS001G006082P00LogP6) = N3.frac (163315198000057153625564269781645020771498636782855350047259077329022085726439936219072130558895662204600933726417927138449021156593407195955031487) (76783526630064341754679220470007655385473155379610492707243714775913588566700764410758488195331974500814427983148978012330933745024098367668079032197345391373759) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2375690441919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2375690441919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5643905075825293512402561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (176667186367 : Int) * (176667186367 : Int) * (5643905075825293512402561 : Int) = (31211294738832310658689 : Int) * 2375690441919 * 2375690441919 := rfl
  have hBridge36 : (q11EdgeS001G006082P00LogY * q11EdgeS001G006082P00LogY) = N3.frac (31211294738832310658689) (5643905075825293512402561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G006082P00LogY ^ 2) = (q11EdgeS001G006082P00LogY * q11EdgeS001G006082P00LogY) := pow_two q11EdgeS001G006082P00LogY
  have hBridge38 : (q11EdgeS001G006082P00LogY ^ 2) = N3.frac (31211294738832310658689) (5643905075825293512402561) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5643905075825293512402561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5643905075825293512402561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5643905075825293512402561 - (31211294738832310658689 : Int) * 1) * (5643905075825293512402561 : Int) = (5612693781086461201743872 : Int) * 1 * 5643905075825293512402561 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G006082P00LogY ^ 2)) = N3.frac (5612693781086461201743872) (5643905075825293512402561) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (76783526630064341754679220470007655385473155379610492707243714775913588566700764410758488195331974500814427983148978012330933745024098367668079032197345391373759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5643905075825293512402561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (76358906929955816820585196960876193428109505659896498784633266174819983525568964853204028356168068377791414881853133537723567100632530048115579137618160562208768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5612693781086461201743872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (163315198000057153625564269781645020771498636782855350047259077329022085726439936219072130558895662204600933726417927138449021156593407195955031487 : Int) * 5643905075825293512402561 * (76358906929955816820585196960876193428109505659896498784633266174819983525568964853204028356168068377791414881853133537723567100632530048115579137618160562208768 : Int) = (163315198000057153625564269781645020771498636782855350047259077329022085726439936219072130558895662204600933726417927138449021156593407195955031487 : Int) * 76783526630064341754679220470007655385473155379610492707243714775913588566700764410758488195331974500814427983148978012330933745024098367668079032197345391373759 * (5612693781086461201743872 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G006082P00LogY * q11EdgeS001G006082P00LogP6) / ((1 : Rat) - (q11EdgeS001G006082P00LogY ^ 2))) = N3.frac (163315198000057153625564269781645020771498636782855350047259077329022085726439936219072130558895662204600933726417927138449021156593407195955031487) (76358906929955816820585196960876193428109505659896498784633266174819983525568964853204028356168068377791414881853133537723567100632530048115579137618160562208768) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (76358906929955816820585196960876193428109505659896498784633266174819983525568964853204028356168068377791414881853133537723567100632530048115579137618160562208768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (38179453464977908410292598480438096714054752829948249392316633087409991762784482426602014178084034188895707440926566768861783550316265024057789568809080281104384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (163315198000057153625564269781645020771498636782855350047259077329022085726439936219072130558895662204600933726417927138449021156593407195955031487 : Int) * (38179453464977908410292598480438096714054752829948249392316633087409991762784482426602014178084034188895707440926566768861783550316265024057789568809080281104384 : Int) = (163315198000057153625564269781645020771498636782855350047259077329022085726439936219072130558895662204600933726417927138449021156593407195955031487 : Int) * 1 * 76358906929955816820585196960876193428109505659896498784633266174819983525568964853204028356168068377791414881853133537723567100632530048115579137618160562208768 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G006082P00LogY * q11EdgeS001G006082P00LogP6) / ((1 : Rat) - (q11EdgeS001G006082P00LogY ^ 2)))) = N3.frac (163315198000057153625564269781645020771498636782855350047259077329022085726439936219072130558895662204600933726417927138449021156593407195955031487) (38179453464977908410292598480438096714054752829948249392316633087409991762784482426602014178084034188895707440926566768861783550316265024057789568809080281104384) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS001G006082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G006082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G006082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G006082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((19940293971 : Int) * 1099511627776 - (1276178814143 : Int) * 17179869184) * (1099511627776 : Int) = (1 : Int) * 17179869184 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS001G006082P00LogUp - q11EdgeS001G006082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1276178814143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1276178814143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1276178814143 : Int) = (1 : Int) * 1099511627776 * (1276178814143 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G006082P00LogUp - q11EdgeS001G006082P00LogDown) / q11EdgeS001G006082P00LogDown) = N3.frac (1) (1276178814143) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (249419146726524677036682637666762603140524622467771917800675231736270679230618061423731248380296299184339747290557974693465183225469200515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (38179453464977908410292598480438096714054752829948249392316633087409991762784482426602014178084034188895707440926566768861783550316265024057789568809080281104384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2099869940573784962566092916424095319273011405647153716577414819807549546953146533463110779794621880389263909250961172287398095267394576323178426284499415460741120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((37164501697409856496435663547366321868922422358886182492112438534643077592878303899929707978828117605966618921462006328807597429855274568 : Int) * 38179453464977908410292598480438096714054752829948249392316633087409991762784482426602014178084034188895707440926566768861783550316265024057789568809080281104384 - (163315198000057153625564269781645020771498636782855350047259077329022085726439936219072130558895662204600933726417927138449021156593407195955031487 : Int) * 249419146726524677036682637666762603140524622467771917800675231736270679230618061423731248380296299184339747290557974693465183225469200515) * (2099869940573784962566092916424095319273011405647153716577414819807549546953146533463110779794621880389263909250961172287398095267394576323178426284499415460741120 : Int) = (312889451331335316931035683527780341180860478976690424106829209718235227949394539777718017194180648134353346541320764679333407614263947265926827890617230930439159 : Int) * 249419146726524677036682637666762603140524622467771917800675231736270679230618061423731248380296299184339747290557974693465183225469200515 * 38179453464977908410292598480438096714054752829948249392316633087409991762784482426602014178084034188895707440926566768861783550316265024057789568809080281104384 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G006082P00LogY * q11EdgeS001G006082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G006082P00LogY * q11EdgeS001G006082P00LogP6) / ((1 : Rat) - (q11EdgeS001G006082P00LogY ^ 2))))) = N3.frac (312889451331335316931035683527780341180860478976690424106829209718235227949394539777718017194180648134353346541320764679333407614263947265926827890617230930439159) (2099869940573784962566092916424095319273011405647153716577414819807549546953146533463110779794621880389263909250961172287398095267394576323178426284499415460741120) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G006082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (2099869940573784962566092916424095319273011405647153716577414819807549546953146533463110779794621880389263909250961172287398095267394576323178426284499415460741120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200259203011873718506440440790566951682377949299540874154798013668780283637346890779791906337225139655043021130653493145694551016559083587949602726411763712000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((312889451331335316931035683527780341180860478976690424106829209718235227949394539777718017194180648134353346541320764679333407614263947265926827890617230930439159 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 2099869940573784962566092916424095319273011405647153716577414819807549546953146533463110779794621880389263909250961172287398095267394576323178426284499415460741120) * (200259203011873718506440440790566951682377949299540874154798013668780283637346890779791906337225139655043021130653493145694551016559083587949602726411763712000000000000000000000 : Int) = (307457667258637735520297266728233372801891273530031902457816033907552869542436220769277131065573877291248312906422572187532673912089928104977990751639753169680373840172180186183 : Int) * 2099869940573784962566092916424095319273011405647153716577414819807549546953146533463110779794621880389263909250961172287398095267394576323178426284499415460741120 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G006082P00LogY * q11EdgeS001G006082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G006082P00LogY * q11EdgeS001G006082P00LogP6) / ((1 : Rat) - (q11EdgeS001G006082P00LogY ^ 2))))) + ((q11EdgeS001G006082P00LogK : Rat) * L2.lo)) = N3.frac (307457667258637735520297266728233372801891273530031902457816033907552869542436220769277131065573877291248312906422572187532673912089928104977990751639753169680373840172180186183) (200259203011873718506440440790566951682377949299540874154798013668780283637346890779791906337225139655043021130653493145694551016559083587949602726411763712000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (249419146726524677036682637666762603140524622467771917800675231736270679230618061423731248380296299184339747290557974693465183225469200515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (38179453464977908410292598480438096714054752829948249392316633087409991762784482426602014178084034188895707440926566768861783550316265024057789568809080281104384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2099869940573784962566092916424095319273011405647153716577414819807549546953146533463110779794621880389263909250961172287398095267394576323178426284499415460741120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((37164501697409856496435663547366321868922422358886182492112438534643077592878303899929707978828117605966618921462006328807597429855274568 : Int) * 38179453464977908410292598480438096714054752829948249392316633087409991762784482426602014178084034188895707440926566768861783550316265024057789568809080281104384 + (163315198000057153625564269781645020771498636782855350047259077329022085726439936219072130558895662204600933726417927138449021156593407195955031487 : Int) * 249419146726524677036682637666762603140524622467771917800675231736270679230618061423731248380296299184339747290557974693465183225469200515) * (2099869940573784962566092916424095319273011405647153716577414819807549546953146533463110779794621880389263909250961172287398095267394576323178426284499415460741120 : Int) = (312889451331353281602815689814679153250536459928975288956875323806740426447900732207147925587164746068714825064163270782043313586249176658254053165408785983902729 : Int) * 249419146726524677036682637666762603140524622467771917800675231736270679230618061423731248380296299184339747290557974693465183225469200515 * 38179453464977908410292598480438096714054752829948249392316633087409991762784482426602014178084034188895707440926566768861783550316265024057789568809080281104384 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G006082P00LogY * q11EdgeS001G006082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G006082P00LogY * q11EdgeS001G006082P00LogP6) / ((1 : Rat) - (q11EdgeS001G006082P00LogY ^ 2))))) = N3.frac (312889451331353281602815689814679153250536459928975288956875323806740426447900732207147925587164746068714825064163270782043313586249176658254053165408785983902729) (2099869940573784962566092916424095319273011405647153716577414819807549546953146533463110779794621880389263909250961172287398095267394576323178426284499415460741120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (2099869940573784962566092916424095319273011405647153716577414819807549546953146533463110779794621880389263909250961172287398095267394576323178426284499415460741120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1276178814143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2099869940573784962566092916424095319273011405647153716577414819807549546953146533463110779794621880389263909250961172287398095267394576323178426284499415460741120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((312889451331353281602815689814679153250536459928975288956875323806740426447900732207147925587164746068714825064163270782043313586249176658254053165408785983902729 : Int) * 1276178814143 + (1 : Int) * 2099869940573784962566092916424095319273011405647153716577414819807549546953146533463110779794621880389263909250961172287398095267394576323178426284499415460741120) * (2099869940573784962566092916424095319273011405647153716577414819807549546953146533463110779794621880389263909250961172287398095267394576323178426284499415460741120 : Int) = (312889451332998717114910382592063366940561056091562496860796210387385956611650370142711513707252059850607881948571443361830860892592234967683359549486391908930569 : Int) * 2099869940573784962566092916424095319273011405647153716577414819807549546953146533463110779794621880389263909250961172287398095267394576323178426284499415460741120 * 1276178814143 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G006082P00LogY * q11EdgeS001G006082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G006082P00LogY * q11EdgeS001G006082P00LogP6) / ((1 : Rat) - (q11EdgeS001G006082P00LogY ^ 2))))) + ((q11EdgeS001G006082P00LogUp - q11EdgeS001G006082P00LogDown) / q11EdgeS001G006082P00LogDown)) = N3.frac (312889451332998717114910382592063366940561056091562496860796210387385956611650370142711513707252059850607881948571443361830860892592234967683359549486391908930569) (2099869940573784962566092916424095319273011405647153716577414819807549546953146533463110779794621880389263909250961172287398095267394576323178426284499415460741120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G006082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (2099869940573784962566092916424095319273011405647153716577414819807549546953146533463110779794621880389263909250961172287398095267394576323178426284499415460741120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (200259203011873718506440440790566951682377949299540874154798013668780283637346890779791906337225139655043021130653493145694551016559083587949602726411763712000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((312889451332998717114910382592063366940561056091562496860796210387385956611650370142711513707252059850607881948571443361830860892592234967683359549486391908930569 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 2099869940573784962566092916424095319273011405647153716577414819807549546953146533463110779794621880389263909250961172287398095267394576323178426284499415460741120) * (200259203011873718506440440790566951682377949299540874154798013668780283637346890779791906337225139655043021130653493145694551016559083587949602726411763712000000000000000000000 : Int) = (307457667258796369724024458552710625350569935157583960047586639326754247038717907552553555054581608231416765833710620211068972768522862870443853774387169678463501324738773244857 : Int) * 2099869940573784962566092916424095319273011405647153716577414819807549546953146533463110779794621880389263909250961172287398095267394576323178426284499415460741120 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G006082P00LogY * q11EdgeS001G006082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G006082P00LogY * q11EdgeS001G006082P00LogP6) / ((1 : Rat) - (q11EdgeS001G006082P00LogY ^ 2))))) + ((q11EdgeS001G006082P00LogUp - q11EdgeS001G006082P00LogDown) / q11EdgeS001G006082P00LogDown)) + ((q11EdgeS001G006082P00LogK : Rat) * L2.hi)) = N3.frac (307457667258796369724024458552710625350569935157583960047586639326754247038717907552553555054581608231416765833710620211068972768522862870443853774387169678463501324738773244857) (200259203011873718506440440790566951682377949299540874154798013668780283637346890779791906337225139655043021130653493145694551016559083587949602726411763712000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (200259203011873718506440440790566951682377949299540874154798013668780283637346890779791906337225139655043021130653493145694551016559083587949602726411763712000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1688078625678 : Int) * 200259203011873718506440440790566951682377949299540874154798013668780283637346890779791906337225139655043021130653493145694551016559083587949602726411763712000000000000000000000 ≤ (307457667258637735520297266728233372801891273530031902457816033907552869542436220769277131065573877291248312906422572187532673912089928104977990751639753169680373840172180186183 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 101171126181207946262729923779721505834117092985181871966985594308251064992106324189718655127472050555809523408864723461491133166071007662046829461091573911921896620845074219008 rfl
  have hInt114 : (307457667258637735520297266728233372801891273530031902457816033907552869542436220769277131065573877291248312906422572187532673912089928104977990751639753169680373840172180186183 : Int) * 1099511627776 < ((1688078625678 : Int)+1) * 200259203011873718506440440790566951682377949299540874154798013668780283637346890779791906337225139655043021130653493145694551016559083587949602726411763712000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99088076830665772243710517010845445848260856314359002187812419360529218645240566590073251209753089099233497721788769684203417850488075925902773265320189800078103379154925780991 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G006082P00LogY * q11EdgeS001G006082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G006082P00LogY * q11EdgeS001G006082P00LogP6) / ((1 : Rat) - (q11EdgeS001G006082P00LogY ^ 2))))) + ((q11EdgeS001G006082P00LogK : Rat) * L2.lo))) = N3.frac (1688078625678) 1099511627776 := root129_rdn_cert (1688078625678 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (200259203011873718506440440790566951682377949299540874154798013668780283637346890779791906337225139655043021130653493145694551016559083587949602726411763712000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1688078625680 : Int)-1) * 200259203011873718506440440790566951682377949299540874154798013668780283637346890779791906337225139655043021130653493145694551016559083587949602726411763712000000000000000000000 < (307457667258796369724024458552710625350569935157583960047586639326754247038717907552553555054581608231416765833710620211068972768522862870443853774387169678463501324738773244857 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75332074730368516920672713071074478218611434392414608715300997517603603854005708128152125863101452626880353866266745774780015103703767175756868005471311719860948434077490348031 rfl
  have hInt118 : (307457667258796369724024458552710625350569935157583960047586639326754247038717907552553555054581608231416765833710620211068972768522862870443853774387169678463501324738773244857 : Int) * 1099511627776 ≤ (1688078625680 : Int) * 200259203011873718506440440790566951682377949299540874154798013668780283637346890779791906337225139655043021130653493145694551016559083587949602726411763712000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 124927128281505201585767727719492473463766514907126265439497016151176679783341182651639780474123687028162667264386747370914535912855316412192734720940451992139051565922509651968 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G006082P00LogY * q11EdgeS001G006082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G006082P00LogY * q11EdgeS001G006082P00LogP6) / ((1 : Rat) - (q11EdgeS001G006082P00LogY ^ 2))))) + ((q11EdgeS001G006082P00LogUp - q11EdgeS001G006082P00LogDown) / q11EdgeS001G006082P00LogDown)) + ((q11EdgeS001G006082P00LogK : Rat) * L2.hi))) = N3.frac (1688078625680) 1099511627776 := root129_rup_cert (1688078625680 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G006082P00LogPositive.lo = N3.frac (844039312839) (549755813888) := rfl
  have hBridge121 : q11EdgeS001G006082P00LogPositive.hi = N3.frac (105504914105) (68719476736) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1688078625678 : Int) * 549755813888 = (844039312839 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G006082P00LogY * q11EdgeS001G006082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G006082P00LogY * q11EdgeS001G006082P00LogP6) / ((1 : Rat) - (q11EdgeS001G006082P00LogY ^ 2))))) + ((q11EdgeS001G006082P00LogK : Rat) * L2.lo))) = q11EdgeS001G006082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1688078625680 : Int) * 68719476736 = (105504914105 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G006082P00LogY * q11EdgeS001G006082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G006082P00LogY * q11EdgeS001G006082P00LogP6) / ((1 : Rat) - (q11EdgeS001G006082P00LogY ^ 2))))) + ((q11EdgeS001G006082P00LogUp - q11EdgeS001G006082P00LogDown) / q11EdgeS001G006082P00LogDown)) + ((q11EdgeS001G006082P00LogK : Rat) * L2.hi))) = q11EdgeS001G006082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G006082P00LogValue : QI := ⟨((844039312839 : Rat) / 549755813888), ((105504914105 : Rat) / 68719476736)⟩
theorem q11EdgeS001G006082P00LogValue_exact : logI q11EdgeS001G006082P00LogArgument = q11EdgeS001G006082P00LogValue := by
  refine q11LogI082_exact q11EdgeS001G006082P00LogArgument q11EdgeS001G006082P00LogK q11EdgeS001G006082P00LogPositive q11EdgeS001G006082P00LogValue q11EdgeS001G006082P00LogK_exact q11EdgeS001G006082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G006082P00LogArgument = N3.frac (116363501213729990296191430027925097482637121) (25063694290973776644765473509653828025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25063694290973776644765473509653828025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25063694290973776644765473509653828024999999 rfl
  have hInt7 : (0 : Int) * 25063694290973776644765473509653828025000000 < (116363501213729990296191430027925097482637121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116363501213729990296191430027925097482637120 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G006082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G006082P00LogPositive.lo = N3.frac (844039312839) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G006082P00LogPositive.hi = N3.frac (105504914105) (68719476736) := rfl
  have hBridge11 : q11EdgeS001G006082P00LogValue.lo = N3.frac (844039312839) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G006082P00LogValue.hi = N3.frac (105504914105) (68719476736) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (844039312839 : Int) * 549755813888 = (844039312839 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G006082P00LogPositive.lo = q11EdgeS001G006082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (105504914105 : Int) * 68719476736 = (105504914105 : Int) * 68719476736 := rfl
  have hBridge20 : q11EdgeS001G006082P00LogPositive.hi = q11EdgeS001G006082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G006082P00AtanMagnitude : Rat := ((10779452576006714108511 : Rat) / 408538095350000000000)
def q11EdgeS001G006082P00AtanReduced : Rat := ((408538095350000000000 : Rat) / 10779452576006714108511)
def q11EdgeS001G006082P00AtanRatio : Rat := ((408538095350000000000 : Rat) / 10779452576006714108511)
def q11EdgeS001G006082P00AtanDown : Rat := ((41671168647 : Rat) / 1099511627776)
def q11EdgeS001G006082P00AtanUp : Rat := ((5208896081 : Rat) / 137438953472)
def q11EdgeS001G006082P00AtanIndex : Nat := 0
theorem q11EdgeS001G006082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G006082P00AtanArgument = q11EdgeS001G006082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS001G006082P00AtanArgument = N3.frac (10779452576006714108511) (408538095350000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (408538095350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 408538095349999999999 rfl
  have hInt5 : (0 : Int) * 408538095350000000000 ≤ (10779452576006714108511 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10779452576006714108511 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G006082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G006082P00AtanMagnitude = N3.frac (10779452576006714108511) (408538095350000000000) := rfl
  have hInt8 : (408538095350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (408538095350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (10779452576006714108511 : Int) * 408538095350000000000 = (10779452576006714108511 : Int) * 408538095350000000000 := rfl
  have hBridge11 : q11EdgeS001G006082P00AtanArgument = q11EdgeS001G006082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G006082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS001G006082P00AtanMagnitude = q11EdgeS001G006082P00AtanReduced := by
  have hBridge1 : q11EdgeS001G006082P00AtanMagnitude = N3.frac (10779452576006714108511) (408538095350000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (408538095350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 408538095349999999999 rfl
  have hInt5 : (1 : Int) * 408538095350000000000 < (10779452576006714108511 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10370914480656714108510 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G006082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (408538095350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10779452576006714108511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (10779452576006714108511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 408538095350000000000 * (10779452576006714108511 : Int) = (408538095350000000000 : Int) * 1 * (10779452576006714108511 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G006082P00AtanMagnitude) = N3.frac (408538095350000000000) (10779452576006714108511) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G006082P00AtanReduced = N3.frac (408538095350000000000) (10779452576006714108511) := rfl
  have hInt14 : (10779452576006714108511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (10779452576006714108511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (408538095350000000000 : Int) * 10779452576006714108511 = (408538095350000000000 : Int) * 10779452576006714108511 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G006082P00AtanMagnitude) = q11EdgeS001G006082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G006082P00AtanIndex_exact : atIdx q11EdgeS001G006082P00AtanReduced = q11EdgeS001G006082P00AtanIndex := by
  have hBridge1 : q11EdgeS001G006082P00AtanReduced = N3.frac (408538095350000000000) (10779452576006714108511) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (10779452576006714108511 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10779452576006714108510 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (408538095350000000000 : Int) * 8 < (1 : Int) * 10779452576006714108511 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7511147813206714108510 rfl
  have hBridge13 : q11EdgeS001G006082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G006082P00AtanIndex]
theorem q11EdgeS001G006082P00AtanRatio_exact : (q11EdgeS001G006082P00AtanReduced - (q11EdgeS001G006082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS001G006082P00AtanReduced * ((q11EdgeS001G006082P00AtanIndex : Rat) / 4)) = q11EdgeS001G006082P00AtanRatio := by
  have hBridge1 : q11EdgeS001G006082P00AtanReduced = N3.frac (408538095350000000000) (10779452576006714108511) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G006082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G006082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G006082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G006082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (10779452576006714108511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10779452576006714108511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((408538095350000000000 : Int) * 1 - (0 : Int) * 10779452576006714108511) * (10779452576006714108511 : Int) = (408538095350000000000 : Int) * 10779452576006714108511 * 1 := rfl
  have hBridge16 : (q11EdgeS001G006082P00AtanReduced - ((q11EdgeS001G006082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (408538095350000000000) (10779452576006714108511) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (10779452576006714108511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (408538095350000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 10779452576006714108511 * 1 := rfl
  have hBridge22 : (q11EdgeS001G006082P00AtanReduced * ((q11EdgeS001G006082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G006082P00AtanReduced * ((q11EdgeS001G006082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (10779452576006714108511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10779452576006714108511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (408538095350000000000 : Int) * 1 * (10779452576006714108511 : Int) = (408538095350000000000 : Int) * 10779452576006714108511 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G006082P00AtanReduced - ((q11EdgeS001G006082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G006082P00AtanReduced * ((q11EdgeS001G006082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (408538095350000000000) (10779452576006714108511) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G006082P00AtanRatio = N3.frac (408538095350000000000) (10779452576006714108511) := rfl
  have hInt35 : (10779452576006714108511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (10779452576006714108511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (408538095350000000000 : Int) * 10779452576006714108511 = (408538095350000000000 : Int) * 10779452576006714108511 := rfl
  have hBridge38 : ((q11EdgeS001G006082P00AtanReduced - ((q11EdgeS001G006082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G006082P00AtanReduced * ((q11EdgeS001G006082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G006082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G006082P00AtanDown_exact : rdn q11EdgeS001G006082P00AtanRatio = q11EdgeS001G006082P00AtanDown := by
  have hBridge1 : q11EdgeS001G006082P00AtanRatio = N3.frac (408538095350000000000) (10779452576006714108511) := rfl
  have hInt2 : 0 < (10779452576006714108511 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (41671168647 : Int) * 10779452576006714108511 ≤ (408538095350000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9670827021523860945383 rfl
  have hInt4 : (408538095350000000000 : Int) * 1099511627776 < ((41671168647 : Int)+1) * 10779452576006714108511 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1108625554482853163127 rfl
  have hBridge5 : (rdn q11EdgeS001G006082P00AtanRatio) = N3.frac (41671168647) 1099511627776 := root129_rdn_cert (41671168647 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G006082P00AtanDown = N3.frac (41671168647) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (41671168647 : Int) * 1099511627776 = (41671168647 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G006082P00AtanRatio) = q11EdgeS001G006082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G006082P00AtanUp_exact : rup q11EdgeS001G006082P00AtanRatio = q11EdgeS001G006082P00AtanUp := by
  have hBridge1 : q11EdgeS001G006082P00AtanRatio = N3.frac (408538095350000000000) (10779452576006714108511) := rfl
  have hInt2 : 0 < (10779452576006714108511 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((41671168648 : Int)-1) * 10779452576006714108511 < (408538095350000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9670827021523860945382 rfl
  have hInt4 : (408538095350000000000 : Int) * 1099511627776 ≤ (41671168648 : Int) * 10779452576006714108511 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1108625554482853163128 rfl
  have hBridge5 : (rup q11EdgeS001G006082P00AtanRatio) = N3.frac (41671168648) 1099511627776 := root129_rup_cert (41671168648 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G006082P00AtanUp = N3.frac (5208896081) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (41671168648 : Int) * 137438953472 = (5208896081 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G006082P00AtanRatio) = q11EdgeS001G006082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G006082P00AtanH0 : Rat := ((993690610143206181834892833776306601541366468286293088275562694291072457376417379916121059703726597135527014855755379139597 : Rat) / (385 * 2 ^ 400))
def q11EdgeS001G006082P00AtanH1 : Rat := ((821647002751065028358730951086018472729311033302529785803589281574818339414084186864487287153025321 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS001G006082P00AtanH2 : Rat := ((135907796479672653194084792258117846359475579847075344809748074811886374957 : Rat) / (385 * 2 ^ 240))
def q11EdgeS001G006082P00AtanH3 : Rat := ((16058578584979952504850985730065953357906359536551 : Rat) / (77 * 2 ^ 160))
def q11EdgeS001G006082P00AtanH4 : Rat := ((13282555639093260479472455 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G006082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G006082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G006082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G006082P00AtanP1 : Rat := ((1736486296406715810609 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G006082P00AtanP2 : Rat := ((3015384657608312479143537579127335956950881 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G006082P00AtanP3 : Rat := ((5236174136331891371035645552287068820791878724188726293911696529 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G006082P00AtanP4 : Rat := ((9092544633339599881912155505888741429946017961964625635664967807246794619258646676161 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G006082P00AtanP5 : Rat := ((15789079155260641570110904364548369797296706154368718135614622290157927628737446970748246395183144631192049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G006082P00AtanP6 : Rat := ((27417519585991028522067005432065891356803394347297162434041213427274117300237293984880550679207955606133142054349464554990647841 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G006082P00AtanH6_exact : hsum (-q11EdgeS001G006082P00AtanDown ^ 2) 6 0 = q11EdgeS001G006082P00AtanH6 := by
  have hBridge1 : q11EdgeS001G006082P00AtanDown = N3.frac (41671168647) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41671168647 : Int) * (41671168647 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1736486296406715810609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G006082P00AtanDown * q11EdgeS001G006082P00AtanDown) = N3.frac (1736486296406715810609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P00AtanDown ^ 2) = (q11EdgeS001G006082P00AtanDown * q11EdgeS001G006082P00AtanDown) := pow_two q11EdgeS001G006082P00AtanDown
  have hBridge8 : (q11EdgeS001G006082P00AtanDown ^ 2) = N3.frac (1736486296406715810609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G006082P00AtanDown ^ 2)) = N3.frac (-1736486296406715810609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1736486296406715810609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G006082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G006082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G006082P00AtanH5_exact : hsum (-q11EdgeS001G006082P00AtanDown ^ 2) 5 1 = q11EdgeS001G006082P00AtanH5 := by
  have hBridge1 : q11EdgeS001G006082P00AtanDown = N3.frac (41671168647) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41671168647 : Int) * (41671168647 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1736486296406715810609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G006082P00AtanDown * q11EdgeS001G006082P00AtanDown) = N3.frac (1736486296406715810609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P00AtanDown ^ 2) = (q11EdgeS001G006082P00AtanDown * q11EdgeS001G006082P00AtanDown) := pow_two q11EdgeS001G006082P00AtanDown
  have hBridge8 : (q11EdgeS001G006082P00AtanDown ^ 2) = N3.frac (1736486296406715810609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G006082P00AtanDown ^ 2)) = N3.frac (-1736486296406715810609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1736486296406715810609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G006082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G006082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1736486296406715810609 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G006082P00AtanDown ^ 2)) * q11EdgeS001G006082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G006082P00AtanDown ^ 2)) * q11EdgeS001G006082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G006082P00AtanDown ^ 2)) * q11EdgeS001G006082P00AtanH6)) = q11EdgeS001G006082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G006082P00AtanDown ^ 2) 5 0 q11EdgeS001G006082P00AtanH6 q11EdgeS001G006082P00AtanH5 q11EdgeS001G006082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d4d49025d4b6dd96 : q11EdgeS001G006082P00AtanH4 = N3.frac (13282555639093260479472455) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G006082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082P00AtanH4_exact : hsum (-q11EdgeS001G006082P00AtanDown ^ 2) 4 2 = q11EdgeS001G006082P00AtanH4 := by
  have hBridge1 : q11EdgeS001G006082P00AtanDown = N3.frac (41671168647) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41671168647 : Int) * (41671168647 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1736486296406715810609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G006082P00AtanDown * q11EdgeS001G006082P00AtanDown) = N3.frac (1736486296406715810609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P00AtanDown ^ 2) = (q11EdgeS001G006082P00AtanDown * q11EdgeS001G006082P00AtanDown) := pow_two q11EdgeS001G006082P00AtanDown
  have hBridge8 : (q11EdgeS001G006082P00AtanDown ^ 2) = N3.frac (1736486296406715810609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G006082P00AtanDown ^ 2)) = N3.frac (-1736486296406715810609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1736486296406715810609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G006082P00AtanH4 = N3.frac (13282555639093260479472455) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d4d49025d4b6dd96
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G006082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1736486296406715810609 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1736486296406715810609 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G006082P00AtanDown ^ 2)) * q11EdgeS001G006082P00AtanH5) = N3.frac (-1736486296406715810609) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1736486296406715810609 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13282555639093260479472455 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G006082P00AtanDown ^ 2)) * q11EdgeS001G006082P00AtanH5)) = N3.frac (13282555639093260479472455) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13282555639093260479472455 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13282555639093260479472455 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G006082P00AtanDown ^ 2)) * q11EdgeS001G006082P00AtanH5)) = q11EdgeS001G006082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G006082P00AtanDown ^ 2) 4 1 q11EdgeS001G006082P00AtanH5 q11EdgeS001G006082P00AtanH4 q11EdgeS001G006082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_5dc6946671939982 : q11EdgeS001G006082P00AtanH3 = N3.frac (16058578584979952504850985730065953357906359536551) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G006082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082P00AtanH3_exact : hsum (-q11EdgeS001G006082P00AtanDown ^ 2) 3 3 = q11EdgeS001G006082P00AtanH3 := by
  have hBridge1 : q11EdgeS001G006082P00AtanDown = N3.frac (41671168647) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41671168647 : Int) * (41671168647 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1736486296406715810609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G006082P00AtanDown * q11EdgeS001G006082P00AtanDown) = N3.frac (1736486296406715810609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P00AtanDown ^ 2) = (q11EdgeS001G006082P00AtanDown * q11EdgeS001G006082P00AtanDown) := pow_two q11EdgeS001G006082P00AtanDown
  have hBridge8 : (q11EdgeS001G006082P00AtanDown ^ 2) = N3.frac (1736486296406715810609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G006082P00AtanDown ^ 2)) = N3.frac (-1736486296406715810609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1736486296406715810609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G006082P00AtanH3 = N3.frac (16058578584979952504850985730065953357906359536551) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5dc6946671939982
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G006082P00AtanH4 = N3.frac (13282555639093260479472455) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d4d49025d4b6dd96
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1736486296406715810609 : Int) * (13282555639093260479472455 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-2562775094282799341363918544737122615556919455 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G006082P00AtanDown ^ 2)) * q11EdgeS001G006082P00AtanH4) = N3.frac (-2562775094282799341363918544737122615556919455) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-2562775094282799341363918544737122615556919455 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16058578584979952504850985730065953357906359536551 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G006082P00AtanDown ^ 2)) * q11EdgeS001G006082P00AtanH4)) = N3.frac (16058578584979952504850985730065953357906359536551) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16058578584979952504850985730065953357906359536551 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16058578584979952504850985730065953357906359536551 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G006082P00AtanDown ^ 2)) * q11EdgeS001G006082P00AtanH4)) = q11EdgeS001G006082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G006082P00AtanDown ^ 2) 3 2 q11EdgeS001G006082P00AtanH4 q11EdgeS001G006082P00AtanH3 q11EdgeS001G006082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f586900cb7871b1c : q11EdgeS001G006082P00AtanH2 = N3.frac (135907796479672653194084792258117846359475579847075344809748074811886374957) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G006082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082P00AtanH2_exact : hsum (-q11EdgeS001G006082P00AtanDown ^ 2) 2 4 = q11EdgeS001G006082P00AtanH2 := by
  have hBridge1 : q11EdgeS001G006082P00AtanDown = N3.frac (41671168647) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41671168647 : Int) * (41671168647 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1736486296406715810609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G006082P00AtanDown * q11EdgeS001G006082P00AtanDown) = N3.frac (1736486296406715810609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P00AtanDown ^ 2) = (q11EdgeS001G006082P00AtanDown * q11EdgeS001G006082P00AtanDown) := pow_two q11EdgeS001G006082P00AtanDown
  have hBridge8 : (q11EdgeS001G006082P00AtanDown ^ 2) = N3.frac (1736486296406715810609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G006082P00AtanDown ^ 2)) = N3.frac (-1736486296406715810609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1736486296406715810609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G006082P00AtanH2 = N3.frac (135907796479672653194084792258117846359475579847075344809748074811886374957) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f586900cb7871b1c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G006082P00AtanH3 = N3.frac (16058578584979952504850985730065953357906359536551) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5dc6946671939982
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1736486296406715810609 : Int) * (16058578584979952504850985730065953357906359536551 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-27885501652588036765823059817375871848136042469462993123120537529069559 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G006082P00AtanDown ^ 2)) * q11EdgeS001G006082P00AtanH3) = N3.frac (-27885501652588036765823059817375871848136042469462993123120537529069559) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-27885501652588036765823059817375871848136042469462993123120537529069559 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135907796479672653194084792258117846359475579847075344809748074811886374957 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G006082P00AtanDown ^ 2)) * q11EdgeS001G006082P00AtanH3)) = N3.frac (135907796479672653194084792258117846359475579847075344809748074811886374957) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135907796479672653194084792258117846359475579847075344809748074811886374957 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135907796479672653194084792258117846359475579847075344809748074811886374957 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G006082P00AtanDown ^ 2)) * q11EdgeS001G006082P00AtanH3)) = q11EdgeS001G006082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G006082P00AtanDown ^ 2) 2 3 q11EdgeS001G006082P00AtanH3 q11EdgeS001G006082P00AtanH2 q11EdgeS001G006082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e93569207b636e95 : q11EdgeS001G006082P00AtanH1 = N3.frac (821647002751065028358730951086018472729311033302529785803589281574818339414084186864487287153025321) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G006082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082P00AtanH1_exact : hsum (-q11EdgeS001G006082P00AtanDown ^ 2) 1 5 = q11EdgeS001G006082P00AtanH1 := by
  have hBridge1 : q11EdgeS001G006082P00AtanDown = N3.frac (41671168647) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41671168647 : Int) * (41671168647 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1736486296406715810609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G006082P00AtanDown * q11EdgeS001G006082P00AtanDown) = N3.frac (1736486296406715810609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P00AtanDown ^ 2) = (q11EdgeS001G006082P00AtanDown * q11EdgeS001G006082P00AtanDown) := pow_two q11EdgeS001G006082P00AtanDown
  have hBridge8 : (q11EdgeS001G006082P00AtanDown ^ 2) = N3.frac (1736486296406715810609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G006082P00AtanDown ^ 2)) = N3.frac (-1736486296406715810609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1736486296406715810609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G006082P00AtanH1 = N3.frac (821647002751065028358730951086018472729311033302529785803589281574818339414084186864487287153025321) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e93569207b636e95
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G006082P00AtanH2 = N3.frac (135907796479672653194084792258117846359475579847075344809748074811886374957) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f586900cb7871b1c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1736486296406715810609 : Int) * (135907796479672653194084792258117846359475579847075344809748074811886374957 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-236002026161784454450801929753030464243402601593843542007245812245418337154141631451038772518813 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G006082P00AtanDown ^ 2)) * q11EdgeS001G006082P00AtanH2) = N3.frac (-236002026161784454450801929753030464243402601593843542007245812245418337154141631451038772518813) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-236002026161784454450801929753030464243402601593843542007245812245418337154141631451038772518813 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (821647002751065028358730951086018472729311033302529785803589281574818339414084186864487287153025321 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G006082P00AtanDown ^ 2)) * q11EdgeS001G006082P00AtanH2)) = N3.frac (821647002751065028358730951086018472729311033302529785803589281574818339414084186864487287153025321) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (821647002751065028358730951086018472729311033302529785803589281574818339414084186864487287153025321 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (821647002751065028358730951086018472729311033302529785803589281574818339414084186864487287153025321 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G006082P00AtanDown ^ 2)) * q11EdgeS001G006082P00AtanH2)) = q11EdgeS001G006082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G006082P00AtanDown ^ 2) 1 4 q11EdgeS001G006082P00AtanH2 q11EdgeS001G006082P00AtanH1 q11EdgeS001G006082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ecf21c5af642db08 : q11EdgeS001G006082P00AtanH0 = N3.frac (993690610143206181834892833776306601541366468286293088275562694291072457376417379916121059703726597135527014855755379139597) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G006082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082P00AtanH0_exact : hsum (-q11EdgeS001G006082P00AtanDown ^ 2) 0 6 = q11EdgeS001G006082P00AtanH0 := by
  have hBridge1 : q11EdgeS001G006082P00AtanDown = N3.frac (41671168647) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41671168647 : Int) * (41671168647 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1736486296406715810609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G006082P00AtanDown * q11EdgeS001G006082P00AtanDown) = N3.frac (1736486296406715810609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P00AtanDown ^ 2) = (q11EdgeS001G006082P00AtanDown * q11EdgeS001G006082P00AtanDown) := pow_two q11EdgeS001G006082P00AtanDown
  have hBridge8 : (q11EdgeS001G006082P00AtanDown ^ 2) = N3.frac (1736486296406715810609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G006082P00AtanDown ^ 2)) = N3.frac (-1736486296406715810609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1736486296406715810609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G006082P00AtanH0 = N3.frac (993690610143206181834892833776306601541366468286293088275562694291072457376417379916121059703726597135527014855755379139597) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ecf21c5af642db08
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G006082P00AtanH1 = N3.frac (821647002751065028358730951086018472729311033302529785803589281574818339414084186864487287153025321) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e93569207b636e95
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1736486296406715810609 : Int) * (821647002751065028358730951086018472729311033302529785803589281574818339414084186864487287153025321 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-475592920253625182636047444852970075570261952957964164241157977076877100066480016292401309126467967295706353752405810163 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G006082P00AtanDown ^ 2)) * q11EdgeS001G006082P00AtanH1) = N3.frac (-475592920253625182636047444852970075570261952957964164241157977076877100066480016292401309126467967295706353752405810163) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-475592920253625182636047444852970075570261952957964164241157977076877100066480016292401309126467967295706353752405810163 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (993690610143206181834892833776306601541366468286293088275562694291072457376417379916121059703726597135527014855755379139597 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G006082P00AtanDown ^ 2)) * q11EdgeS001G006082P00AtanH1)) = N3.frac (993690610143206181834892833776306601541366468286293088275562694291072457376417379916121059703726597135527014855755379139597) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (993690610143206181834892833776306601541366468286293088275562694291072457376417379916121059703726597135527014855755379139597 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (993690610143206181834892833776306601541366468286293088275562694291072457376417379916121059703726597135527014855755379139597 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G006082P00AtanDown ^ 2)) * q11EdgeS001G006082P00AtanH1)) = q11EdgeS001G006082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G006082P00AtanDown ^ 2) 0 5 q11EdgeS001G006082P00AtanH1 q11EdgeS001G006082P00AtanH0 q11EdgeS001G006082P00AtanH1_exact hBridge33
theorem q11EdgeS001G006082P00AtanP0_exact : (q11EdgeS001G006082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G006082P00AtanP0 := by
  have hBridge1 : q11EdgeS001G006082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G006082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_6786b841475f80b7 : q11EdgeS001G006082P00AtanP1 = N3.frac (1736486296406715810609) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G006082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082P00AtanP1_exact : (q11EdgeS001G006082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G006082P00AtanP1 := by
  have hBridge1 : q11EdgeS001G006082P00AtanP1 = N3.frac (1736486296406715810609) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6786b841475f80b7
  have hBridge2 : q11EdgeS001G006082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G006082P00AtanDown = N3.frac (41671168647) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (41671168647 : Int) * (41671168647 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1736486296406715810609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G006082P00AtanDown * q11EdgeS001G006082P00AtanDown) = N3.frac (1736486296406715810609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082P00AtanDown ^ 2) = (q11EdgeS001G006082P00AtanDown * q11EdgeS001G006082P00AtanDown) := pow_two q11EdgeS001G006082P00AtanDown
  have hBridge10 : (q11EdgeS001G006082P00AtanDown ^ 2) = N3.frac (1736486296406715810609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1736486296406715810609 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1736486296406715810609 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G006082P00AtanP0 * (q11EdgeS001G006082P00AtanDown ^ 2)) = N3.frac (1736486296406715810609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1736486296406715810609 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1736486296406715810609 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G006082P00AtanP0 * (q11EdgeS001G006082P00AtanDown ^ 2)) = q11EdgeS001G006082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082P00AtanDown ^ 2) 0 q11EdgeS001G006082P00AtanP0 q11EdgeS001G006082P00AtanP1 q11EdgeS001G006082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e85c3c3ec6ff9035 : q11EdgeS001G006082P00AtanP2 = N3.frac (3015384657608312479143537579127335956950881) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G006082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082P00AtanP2_exact : (q11EdgeS001G006082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G006082P00AtanP2 := by
  have hBridge1 : q11EdgeS001G006082P00AtanP2 = N3.frac (3015384657608312479143537579127335956950881) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e85c3c3ec6ff9035
  have hBridge2 : q11EdgeS001G006082P00AtanP1 = N3.frac (1736486296406715810609) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6786b841475f80b7
  have hBridge3 : q11EdgeS001G006082P00AtanDown = N3.frac (41671168647) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (41671168647 : Int) * (41671168647 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1736486296406715810609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G006082P00AtanDown * q11EdgeS001G006082P00AtanDown) = N3.frac (1736486296406715810609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082P00AtanDown ^ 2) = (q11EdgeS001G006082P00AtanDown * q11EdgeS001G006082P00AtanDown) := pow_two q11EdgeS001G006082P00AtanDown
  have hBridge10 : (q11EdgeS001G006082P00AtanDown ^ 2) = N3.frac (1736486296406715810609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1736486296406715810609 : Int) * (1736486296406715810609 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (3015384657608312479143537579127335956950881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G006082P00AtanP1 * (q11EdgeS001G006082P00AtanDown ^ 2)) = N3.frac (3015384657608312479143537579127335956950881) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3015384657608312479143537579127335956950881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (3015384657608312479143537579127335956950881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G006082P00AtanP1 * (q11EdgeS001G006082P00AtanDown ^ 2)) = q11EdgeS001G006082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082P00AtanDown ^ 2) 1 q11EdgeS001G006082P00AtanP1 q11EdgeS001G006082P00AtanP2 q11EdgeS001G006082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_33d0225afecad379 : q11EdgeS001G006082P00AtanP3 = N3.frac (5236174136331891371035645552287068820791878724188726293911696529) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G006082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082P00AtanP3_exact : (q11EdgeS001G006082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G006082P00AtanP3 := by
  have hBridge1 : q11EdgeS001G006082P00AtanP3 = N3.frac (5236174136331891371035645552287068820791878724188726293911696529) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_33d0225afecad379
  have hBridge2 : q11EdgeS001G006082P00AtanP2 = N3.frac (3015384657608312479143537579127335956950881) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e85c3c3ec6ff9035
  have hBridge3 : q11EdgeS001G006082P00AtanDown = N3.frac (41671168647) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (41671168647 : Int) * (41671168647 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1736486296406715810609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G006082P00AtanDown * q11EdgeS001G006082P00AtanDown) = N3.frac (1736486296406715810609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082P00AtanDown ^ 2) = (q11EdgeS001G006082P00AtanDown * q11EdgeS001G006082P00AtanDown) := pow_two q11EdgeS001G006082P00AtanDown
  have hBridge10 : (q11EdgeS001G006082P00AtanDown ^ 2) = N3.frac (1736486296406715810609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3015384657608312479143537579127335956950881 : Int) * (1736486296406715810609 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (5236174136331891371035645552287068820791878724188726293911696529 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G006082P00AtanP2 * (q11EdgeS001G006082P00AtanDown ^ 2)) = N3.frac (5236174136331891371035645552287068820791878724188726293911696529) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5236174136331891371035645552287068820791878724188726293911696529 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (5236174136331891371035645552287068820791878724188726293911696529 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G006082P00AtanP2 * (q11EdgeS001G006082P00AtanDown ^ 2)) = q11EdgeS001G006082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082P00AtanDown ^ 2) 2 q11EdgeS001G006082P00AtanP2 q11EdgeS001G006082P00AtanP3 q11EdgeS001G006082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d1aea4333ef1e9eb : q11EdgeS001G006082P00AtanP4 = N3.frac (9092544633339599881912155505888741429946017961964625635664967807246794619258646676161) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G006082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082P00AtanP4_exact : (q11EdgeS001G006082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G006082P00AtanP4 := by
  have hBridge1 : q11EdgeS001G006082P00AtanP4 = N3.frac (9092544633339599881912155505888741429946017961964625635664967807246794619258646676161) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d1aea4333ef1e9eb
  have hBridge2 : q11EdgeS001G006082P00AtanP3 = N3.frac (5236174136331891371035645552287068820791878724188726293911696529) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_33d0225afecad379
  have hBridge3 : q11EdgeS001G006082P00AtanDown = N3.frac (41671168647) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (41671168647 : Int) * (41671168647 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1736486296406715810609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G006082P00AtanDown * q11EdgeS001G006082P00AtanDown) = N3.frac (1736486296406715810609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082P00AtanDown ^ 2) = (q11EdgeS001G006082P00AtanDown * q11EdgeS001G006082P00AtanDown) := pow_two q11EdgeS001G006082P00AtanDown
  have hBridge10 : (q11EdgeS001G006082P00AtanDown ^ 2) = N3.frac (1736486296406715810609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5236174136331891371035645552287068820791878724188726293911696529 : Int) * (1736486296406715810609 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (9092544633339599881912155505888741429946017961964625635664967807246794619258646676161 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G006082P00AtanP3 * (q11EdgeS001G006082P00AtanDown ^ 2)) = N3.frac (9092544633339599881912155505888741429946017961964625635664967807246794619258646676161) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9092544633339599881912155505888741429946017961964625635664967807246794619258646676161 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (9092544633339599881912155505888741429946017961964625635664967807246794619258646676161 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G006082P00AtanP3 * (q11EdgeS001G006082P00AtanDown ^ 2)) = q11EdgeS001G006082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082P00AtanDown ^ 2) 3 q11EdgeS001G006082P00AtanP3 q11EdgeS001G006082P00AtanP4 q11EdgeS001G006082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_af0bf17cf10500a9 : q11EdgeS001G006082P00AtanP5 = N3.frac (15789079155260641570110904364548369797296706154368718135614622290157927628737446970748246395183144631192049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G006082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082P00AtanP5_exact : (q11EdgeS001G006082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G006082P00AtanP5 := by
  have hBridge1 : q11EdgeS001G006082P00AtanP5 = N3.frac (15789079155260641570110904364548369797296706154368718135614622290157927628737446970748246395183144631192049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_af0bf17cf10500a9
  have hBridge2 : q11EdgeS001G006082P00AtanP4 = N3.frac (9092544633339599881912155505888741429946017961964625635664967807246794619258646676161) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d1aea4333ef1e9eb
  have hBridge3 : q11EdgeS001G006082P00AtanDown = N3.frac (41671168647) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (41671168647 : Int) * (41671168647 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1736486296406715810609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G006082P00AtanDown * q11EdgeS001G006082P00AtanDown) = N3.frac (1736486296406715810609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082P00AtanDown ^ 2) = (q11EdgeS001G006082P00AtanDown * q11EdgeS001G006082P00AtanDown) := pow_two q11EdgeS001G006082P00AtanDown
  have hBridge10 : (q11EdgeS001G006082P00AtanDown ^ 2) = N3.frac (1736486296406715810609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9092544633339599881912155505888741429946017961964625635664967807246794619258646676161 : Int) * (1736486296406715810609 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (15789079155260641570110904364548369797296706154368718135614622290157927628737446970748246395183144631192049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G006082P00AtanP4 * (q11EdgeS001G006082P00AtanDown ^ 2)) = N3.frac (15789079155260641570110904364548369797296706154368718135614622290157927628737446970748246395183144631192049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15789079155260641570110904364548369797296706154368718135614622290157927628737446970748246395183144631192049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (15789079155260641570110904364548369797296706154368718135614622290157927628737446970748246395183144631192049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G006082P00AtanP4 * (q11EdgeS001G006082P00AtanDown ^ 2)) = q11EdgeS001G006082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082P00AtanDown ^ 2) 4 q11EdgeS001G006082P00AtanP4 q11EdgeS001G006082P00AtanP5 q11EdgeS001G006082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_6548b91f375737e5 : q11EdgeS001G006082P00AtanP6 = N3.frac (27417519585991028522067005432065891356803394347297162434041213427274117300237293984880550679207955606133142054349464554990647841) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G006082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082P00AtanP6_exact : (q11EdgeS001G006082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G006082P00AtanP6 := by
  have hBridge1 : q11EdgeS001G006082P00AtanP6 = N3.frac (27417519585991028522067005432065891356803394347297162434041213427274117300237293984880550679207955606133142054349464554990647841) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_6548b91f375737e5
  have hBridge2 : q11EdgeS001G006082P00AtanP5 = N3.frac (15789079155260641570110904364548369797296706154368718135614622290157927628737446970748246395183144631192049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_af0bf17cf10500a9
  have hBridge3 : q11EdgeS001G006082P00AtanDown = N3.frac (41671168647) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (41671168647 : Int) * (41671168647 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1736486296406715810609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G006082P00AtanDown * q11EdgeS001G006082P00AtanDown) = N3.frac (1736486296406715810609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082P00AtanDown ^ 2) = (q11EdgeS001G006082P00AtanDown * q11EdgeS001G006082P00AtanDown) := pow_two q11EdgeS001G006082P00AtanDown
  have hBridge10 : (q11EdgeS001G006082P00AtanDown ^ 2) = N3.frac (1736486296406715810609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15789079155260641570110904364548369797296706154368718135614622290157927628737446970748246395183144631192049 : Int) * (1736486296406715810609 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (27417519585991028522067005432065891356803394347297162434041213427274117300237293984880550679207955606133142054349464554990647841 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G006082P00AtanP5 * (q11EdgeS001G006082P00AtanDown ^ 2)) = N3.frac (27417519585991028522067005432065891356803394347297162434041213427274117300237293984880550679207955606133142054349464554990647841) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (27417519585991028522067005432065891356803394347297162434041213427274117300237293984880550679207955606133142054349464554990647841 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (27417519585991028522067005432065891356803394347297162434041213427274117300237293984880550679207955606133142054349464554990647841 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G006082P00AtanP5 * (q11EdgeS001G006082P00AtanDown ^ 2)) = q11EdgeS001G006082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082P00AtanDown ^ 2) 5 q11EdgeS001G006082P00AtanP5 q11EdgeS001G006082P00AtanP6 q11EdgeS001G006082P00AtanP5_exact hBridge19
def q11EdgeS001G006082P00AtanSeries : QI := ⟨((650773517666703473717291643267598185814916927751294953755397211116238139297338867916226948907957768825525525003075774757337437786341906915902811739914093980697 : Rat) / (5005 * 2 ^ 520)), ((650773517682327826091363647949361561442503560294856489925650492160853459078646855695894546704171331158772895856429646671992795897693148589954000209247105979367 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS001G006082P00AtanShifted : QI := ⟨((650773517666703473717291643267598185814916927751294953755397211116238139297338867916226948907957768825525525003075774757337437786341906915902811739914093980697 : Rat) / (5005 * 2 ^ 520)), ((650773517682327826091363647949361561442503560294856489925650492160853459078646855695894546704171331158772895856429646671992795897693148589954000209247105979367 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS001G006082P00AtanPositive : QI := ⟨((502284657506902461271521425645153525608380290943487230543150452466080943041814073985617245529632629424828381712738421213775359122424236042078667632588826249202485470094781173 : Rat) / (95462799072265625 * 2 ^ 520)), ((502284657507200472144552427411437469350871014864158073072472830438448390488949164085194704996156309800603354597052582934696089297588213587058538950341272738620035223836857611 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS001G006082P00AtanValue : QI := ⟨((1685457592339 : Rat) / 1099511627776), ((1685457592341 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_2465738903b8a55d : q11EdgeS001G006082P00AtanSeries.lo = N3.frac (650773517666703473717291643267598185814916927751294953755397211116238139297338867916226948907957768825525525003075774757337437786341906915902811739914093980697) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G006082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6af7138c0768e9a1 : q11EdgeS001G006082P00AtanSeries.hi = N3.frac (650773517682327826091363647949361561442503560294856489925650492160853459078646855695894546704171331158772895856429646671992795897693148589954000209247105979367) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G006082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082P00AtanSeries_exact : atser q11EdgeS001G006082P00AtanRatio = q11EdgeS001G006082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G006082P00AtanRatio q11EdgeS001G006082P00AtanDown q11EdgeS001G006082P00AtanUp q11EdgeS001G006082P00AtanH0 q11EdgeS001G006082P00AtanP6 q11EdgeS001G006082P00AtanSeries
    q11EdgeS001G006082P00AtanDown_exact q11EdgeS001G006082P00AtanUp_exact q11EdgeS001G006082P00AtanH0_exact q11EdgeS001G006082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G006082P00AtanDown = N3.frac (41671168647) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G006082P00AtanUp = N3.frac (5208896081) (137438953472) := rfl
  have hBridge6 : q11EdgeS001G006082P00AtanH0 = N3.frac (993690610143206181834892833776306601541366468286293088275562694291072457376417379916121059703726597135527014855755379139597) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ecf21c5af642db08
  have hBridge7 : q11EdgeS001G006082P00AtanP6 = N3.frac (27417519585991028522067005432065891356803394347297162434041213427274117300237293984880550679207955606133142054349464554990647841) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_6548b91f375737e5
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (41671168647 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41671168647 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G006082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (41671168647 : Int) * (993690610143206181834892833776306601541366468286293088275562694291072457376417379916121059703726597135527014855755379139597 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (41408248998217873624534767185464210265609712246788896360001431442624984477829407799146551392982346883613973351278656782703572342615259 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G006082P00AtanDown * q11EdgeS001G006082P00AtanH0) = N3.frac (41408248998217873624534767185464210265609712246788896360001431442624984477829407799146551392982346883613973351278656782703572342615259) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (41671168647 : Int) * (27417519585991028522067005432065891356803394347297162434041213427274117300237293984880550679207955606133142054349464554990647841 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1142520082550257768172041344393882860345733896668266544413484418476460611516248610762876095503505114447263270082804577345164091690097441127 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G006082P00AtanDown * q11EdgeS001G006082P00AtanP6) = N3.frac (1142520082550257768172041344393882860345733896668266544413484418476460611516248610762876095503505114447263270082804577345164091690097441127) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1142520082550257768172041344393882860345733896668266544413484418476460611516248610762876095503505114447263270082804577345164091690097441127 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1142520082550257768172041344393882860345733896668266544413484418476460611516248610762876095503505114447263270082804577345164091690097441127 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G006082P00AtanDown * q11EdgeS001G006082P00AtanP6) / (13 : Rat)) = N3.frac (1142520082550257768172041344393882860345733896668266544413484418476460611516248610762876095503505114447263270082804577345164091690097441127) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((41408248998217873624534767185464210265609712246788896360001431442624984477829407799146551392982346883613973351278656782703572342615259 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1142520082550257768172041344393882860345733896668266544413484418476460611516248610762876095503505114447263270082804577345164091690097441127 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (650773517666703473717291643267598185814916927751294953755397211116238139297338867916226948907957768825525525003075774757337437786341906915902811739914093980697 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G006082P00AtanDown * q11EdgeS001G006082P00AtanH0) - ((q11EdgeS001G006082P00AtanDown * q11EdgeS001G006082P00AtanP6) / (13 : Rat))) = N3.frac (650773517666703473717291643267598185814916927751294953755397211116238139297338867916226948907957768825525525003075774757337437786341906915902811739914093980697) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((41408248998217873624534767185464210265609712246788896360001431442624984477829407799146551392982346883613973351278656782703572342615259 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1142520082550257768172041344393882860345733896668266544413484418476460611516248610762876095503505114447263270082804577345164091690097441127 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (650773517666703474597032106831296667307388762934584756221612311550803378495721870143101619775469199112940118540774712881730155750101431471679162341289123648487 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G006082P00AtanDown * q11EdgeS001G006082P00AtanH0) + ((q11EdgeS001G006082P00AtanDown * q11EdgeS001G006082P00AtanP6) / (13 : Rat))) = N3.frac (650773517666703474597032106831296667307388762934584756221612311550803378495721870143101619775469199112940118540774712881730155750101431471679162341289123648487) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((5208896081 : Int) * 1099511627776 - (41671168647 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G006082P00AtanUp - q11EdgeS001G006082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((650773517666703474597032106831296667307388762934584756221612311550803378495721870143101619775469199112940118540774712881730155750101431471679162341289123648487 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (650773517682327826091363647949361561442503560294856489925650492160853459078646855695894546704171331158772895856429646671992795897693148589954000209247105979367 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G006082P00AtanDown * q11EdgeS001G006082P00AtanH0) + ((q11EdgeS001G006082P00AtanDown * q11EdgeS001G006082P00AtanP6) / (13 : Rat))) + (q11EdgeS001G006082P00AtanUp - q11EdgeS001G006082P00AtanDown)) = N3.frac (650773517682327826091363647949361561442503560294856489925650492160853459078646855695894546704171331158772895856429646671992795897693148589954000209247105979367) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G006082P00AtanSeries.lo = N3.frac (650773517666703473717291643267598185814916927751294953755397211116238139297338867916226948907957768825525525003075774757337437786341906915902811739914093980697) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2465738903b8a55d
  have hBridge52 : q11EdgeS001G006082P00AtanSeries.hi = N3.frac (650773517682327826091363647949361561442503560294856489925650492160853459078646855695894546704171331158772895856429646671992795897693148589954000209247105979367) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6af7138c0768e9a1
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (650773517666703473717291643267598185814916927751294953755397211116238139297338867916226948907957768825525525003075774757337437786341906915902811739914093980697 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (650773517666703473717291643267598185814916927751294953755397211116238139297338867916226948907957768825525525003075774757337437786341906915902811739914093980697 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G006082P00AtanDown * q11EdgeS001G006082P00AtanH0) - ((q11EdgeS001G006082P00AtanDown * q11EdgeS001G006082P00AtanP6) / (13 : Rat))) = q11EdgeS001G006082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (650773517682327826091363647949361561442503560294856489925650492160853459078646855695894546704171331158772895856429646671992795897693148589954000209247105979367 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (650773517682327826091363647949361561442503560294856489925650492160853459078646855695894546704171331158772895856429646671992795897693148589954000209247105979367 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G006082P00AtanDown * q11EdgeS001G006082P00AtanH0) + ((q11EdgeS001G006082P00AtanDown * q11EdgeS001G006082P00AtanP6) / (13 : Rat))) + (q11EdgeS001G006082P00AtanUp - q11EdgeS001G006082P00AtanDown)) = q11EdgeS001G006082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_056bcc8e8dccb02b : q11EdgeS001G006082P00AtanShifted.lo = N3.frac (650773517666703473717291643267598185814916927751294953755397211116238139297338867916226948907957768825525525003075774757337437786341906915902811739914093980697) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G006082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_08909284a420d380 : q11EdgeS001G006082P00AtanShifted.hi = N3.frac (650773517682327826091363647949361561442503560294856489925650492160853459078646855695894546704171331158772895856429646671992795897693148589954000209247105979367) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G006082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082P00AtanShifted_exact : atanS q11EdgeS001G006082P00AtanReduced = q11EdgeS001G006082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G006082P00AtanReduced q11EdgeS001G006082P00AtanRatio q11EdgeS001G006082P00AtanIndex q11EdgeS001G006082P00AtanSeries q11EdgeS001G006082P00AtanShifted
    q11EdgeS001G006082P00AtanIndex_exact q11EdgeS001G006082P00AtanRatio_exact q11EdgeS001G006082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G006082P00AtanSeries.lo = N3.frac (650773517666703473717291643267598185814916927751294953755397211116238139297338867916226948907957768825525525003075774757337437786341906915902811739914093980697) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2465738903b8a55d
  have hBridge5 : q11EdgeS001G006082P00AtanSeries.hi = N3.frac (650773517682327826091363647949361561442503560294856489925650492160853459078646855695894546704171331158772895856429646671992795897693148589954000209247105979367) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6af7138c0768e9a1
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (650773517666703473717291643267598185814916927751294953755397211116238139297338867916226948907957768825525525003075774757337437786341906915902811739914093980697 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (650773517666703473717291643267598185814916927751294953755397211116238139297338867916226948907957768825525525003075774757337437786341906915902811739914093980697 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G006082P00AtanSeries.lo) = N3.frac (650773517666703473717291643267598185814916927751294953755397211116238139297338867916226948907957768825525525003075774757337437786341906915902811739914093980697) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (650773517682327826091363647949361561442503560294856489925650492160853459078646855695894546704171331158772895856429646671992795897693148589954000209247105979367 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (650773517682327826091363647949361561442503560294856489925650492160853459078646855695894546704171331158772895856429646671992795897693148589954000209247105979367 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G006082P00AtanSeries.hi) = N3.frac (650773517682327826091363647949361561442503560294856489925650492160853459078646855695894546704171331158772895856429646671992795897693148589954000209247105979367) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G006082P00AtanShifted.lo = N3.frac (650773517666703473717291643267598185814916927751294953755397211116238139297338867916226948907957768825525525003075774757337437786341906915902811739914093980697) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_056bcc8e8dccb02b
  have hBridge17 : q11EdgeS001G006082P00AtanShifted.hi = N3.frac (650773517682327826091363647949361561442503560294856489925650492160853459078646855695894546704171331158772895856429646671992795897693148589954000209247105979367) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_08909284a420d380
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (650773517666703473717291643267598185814916927751294953755397211116238139297338867916226948907957768825525525003075774757337437786341906915902811739914093980697 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (650773517666703473717291643267598185814916927751294953755397211116238139297338867916226948907957768825525525003075774757337437786341906915902811739914093980697 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G006082P00AtanSeries.lo) = q11EdgeS001G006082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (650773517682327826091363647949361561442503560294856489925650492160853459078646855695894546704171331158772895856429646671992795897693148589954000209247105979367 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (650773517682327826091363647949361561442503560294856489925650492160853459078646855695894546704171331158772895856429646671992795897693148589954000209247105979367 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G006082P00AtanSeries.hi) = q11EdgeS001G006082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G006082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_902ec1d9f200be65 : q11EdgeS001G006082P00AtanPositive.lo = N3.frac (502284657506902461271521425645153525608380290943487230543150452466080943041814073985617245529632629424828381712738421213775359122424236042078667632588826249202485470094781173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G006082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d963d52958e1c402 : q11EdgeS001G006082P00AtanPositive.hi = N3.frac (502284657507200472144552427411437469350871014864158073072472830438448390488949164085194704996156309800603354597052582934696089297588213587058538950341272738620035223836857611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G006082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082P00AtanPositive_exact : atanP q11EdgeS001G006082P00AtanMagnitude = q11EdgeS001G006082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G006082P00AtanMagnitude q11EdgeS001G006082P00AtanReduced q11EdgeS001G006082P00AtanShifted q11EdgeS001G006082P00AtanPositive
    q11EdgeS001G006082P00AtanReduced_exact q11EdgeS001G006082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G006082P00AtanMagnitude = N3.frac (10779452576006714108511) (408538095350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (408538095350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 408538095349999999999 rfl
  have hInt7 : (1 : Int) * 408538095350000000000 < (10779452576006714108511 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10370914480656714108510 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G006082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G006082P00AtanShifted.lo = N3.frac (650773517666703473717291643267598185814916927751294953755397211116238139297338867916226948907957768825525525003075774757337437786341906915902811739914093980697) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_056bcc8e8dccb02b
  have hBridge24 : q11EdgeS001G006082P00AtanShifted.hi = N3.frac (650773517682327826091363647949361561442503560294856489925650492160853459078646855695894546704171331158772895856429646671992795897693148589954000209247105979367) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_08909284a420d380
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (650773517682327826091363647949361561442503560294856489925650492160853459078646855695894546704171331158772895856429646671992795897693148589954000209247105979367 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (502284657506902461271521425645153525608380290943487230543150452466080943041814073985617245529632629424828381712738421213775359122424236042078667632588826249202485470094781173 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G006082P00AtanShifted.hi) = N3.frac (502284657506902461271521425645153525608380290943487230543150452466080943041814073985617245529632629424828381712738421213775359122424236042078667632588826249202485470094781173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (650773517666703473717291643267598185814916927751294953755397211116238139297338867916226948907957768825525525003075774757337437786341906915902811739914093980697 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (502284657507200472144552427411437469350871014864158073072472830438448390488949164085194704996156309800603354597052582934696089297588213587058538950341272738620035223836857611 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G006082P00AtanShifted.lo) = N3.frac (502284657507200472144552427411437469350871014864158073072472830438448390488949164085194704996156309800603354597052582934696089297588213587058538950341272738620035223836857611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G006082P00AtanPositive.lo = N3.frac (502284657506902461271521425645153525608380290943487230543150452466080943041814073985617245529632629424828381712738421213775359122424236042078667632588826249202485470094781173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_902ec1d9f200be65
  have hBridge46 : q11EdgeS001G006082P00AtanPositive.hi = N3.frac (502284657507200472144552427411437469350871014864158073072472830438448390488949164085194704996156309800603354597052582934696089297588213587058538950341272738620035223836857611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d963d52958e1c402
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (502284657506902461271521425645153525608380290943487230543150452466080943041814073985617245529632629424828381712738421213775359122424236042078667632588826249202485470094781173 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (502284657506902461271521425645153525608380290943487230543150452466080943041814073985617245529632629424828381712738421213775359122424236042078667632588826249202485470094781173 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G006082P00AtanShifted.hi) = q11EdgeS001G006082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (502284657507200472144552427411437469350871014864158073072472830438448390488949164085194704996156309800603354597052582934696089297588213587058538950341272738620035223836857611 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (502284657507200472144552427411437469350871014864158073072472830438448390488949164085194704996156309800603354597052582934696089297588213587058538950341272738620035223836857611 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G006082P00AtanShifted.lo) = q11EdgeS001G006082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G006082P00AtanValue_exact : atanI q11EdgeS001G006082P00AtanArgument = q11EdgeS001G006082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G006082P00AtanArgument q11EdgeS001G006082P00AtanMagnitude q11EdgeS001G006082P00AtanPositive q11EdgeS001G006082P00AtanValue
    q11EdgeS001G006082P00AtanMagnitude_exact q11EdgeS001G006082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G006082P00AtanArgument = N3.frac (10779452576006714108511) (408538095350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (408538095350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 408538095349999999999 rfl
  have hInt7 : (0 : Int) * 408538095350000000000 ≤ (10779452576006714108511 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10779452576006714108511 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G006082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G006082P00AtanPositive.lo = N3.frac (502284657506902461271521425645153525608380290943487230543150452466080943041814073985617245529632629424828381712738421213775359122424236042078667632588826249202485470094781173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_902ec1d9f200be65
  have hBridge10 : q11EdgeS001G006082P00AtanPositive.hi = N3.frac (502284657507200472144552427411437469350871014864158073072472830438448390488949164085194704996156309800603354597052582934696089297588213587058538950341272738620035223836857611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d963d52958e1c402
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1685457592339 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (502284657506902461271521425645153525608380290943487230543150452466080943041814073985617245529632629424828381712738421213775359122424236042078667632588826249202485470094781173 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 75322620511380583431369899663520709211125605061013468484411326336831301050979851617099032772312093494766679071976954506274540384716707681586433771275974648901416527748661248 rfl
  have hInt13 : (502284657506902461271521425645153525608380290943487230543150452466080943041814073985617245529632629424828381712738421213775359122424236042078667632588826249202485470094781173 : Int) * 1099511627776 < ((1685457592339 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 252343779339023217756950388988921965925760263747897316942866139609591691969128071326716303469510912636037078009191808601748106995526420163051751840420562951098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS001G006082P00AtanPositive.lo) = N3.frac (1685457592339) 1099511627776 := root129_rdn_cert (1685457592339 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1685457592341 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (502284657507200472144552427411437469350871014864158073072472830438448390488949164085194704996156309800603354597052582934696089297588213587058538950341272738620035223836857611 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 75322640762240393201839709929863268671658499568719497717992351384046931185706316509396086549176880878488613129269659755278451204004149573954813545406324927319828135344603135 rfl
  have hInt17 : (502284657507200472144552427411437469350871014864158073072472830438448390488949164085194704996156309800603354597052582934696089297588213587058538950341272738620035223836857611 : Int) * 1099511627776 ≤ (1685457592341 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 252343759088163407986480578722579406465227369240191287709285114562376061834401606434419249692646125252315143951899103352744196176238978270683372066290212672680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS001G006082P00AtanPositive.hi) = N3.frac (1685457592341) 1099511627776 := root129_rup_cert (1685457592341 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G006082P00AtanValue.lo = N3.frac (1685457592339) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G006082P00AtanValue.hi = N3.frac (1685457592341) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1685457592339 : Int) * 1099511627776 = (1685457592339 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G006082P00AtanPositive.lo) = q11EdgeS001G006082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1685457592341 : Int) * 1099511627776 = (1685457592341 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G006082P00AtanPositive.hi) = q11EdgeS001G006082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G006082P00 : EV := ⟨⟨((-103132607847 : Rat) / 274877906944), ((-412530431385 : Rat) / 1099511627776)⟩, ⟨((844039312839 : Rat) / 1099511627776), ((105504914105 : Rat) / 137438953472)⟩, ⟨((1685457592339 : Rat) / 1099511627776), ((1685457592341 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G006082P00AtU_exact : edge q11EdgeS001G006082P00U q11EdgeS001G006082Y = q11EdgeS001G006082P00 := by
  refine q11Edge082_exact q11EdgeS001G006082P00U q11EdgeS001G006082Y q11EdgeS001G006082P00LogArgument q11EdgeS001G006082P00AtanArgument q11EdgeS001G006082P00LogValue q11EdgeS001G006082P00AtanValue q11EdgeS001G006082P00
    q11EdgeS001G006082P00LogArgument_exact q11EdgeS001G006082P00AtanArgument_exact q11EdgeS001G006082P00LogValue_exact q11EdgeS001G006082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G006082P00U = N3.frac (10779452576006714108511) (5006365377294567445000) := rfl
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
  have hInt18 : (0 : Int) * 5006365377294567445000 ≤ (10779452576006714108511 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10779452576006714108511 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G006082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1001273075458913489 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1001273075458913488 rfl
  have hInt22 : (0 : Int) * 1001273075458913489 ≤ (81707619070000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 81707619070000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G006082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G006082P00LogValue.lo = N3.frac (844039312839) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G006082P00LogValue.hi = N3.frac (105504914105) (68719476736) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (844039312839 : Int) * (1099511627776 : Int) = (844039312839 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082P00LogValue.lo) = N3.frac (844039312839) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (105504914105 : Int) * (137438953472 : Int) = (105504914105 : Int) * 2 * 68719476736 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082P00LogValue.hi) = N3.frac (105504914105) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G006082P00AtanValue.lo = N3.frac (1685457592339) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G006082P00AtanValue.hi = N3.frac (1685457592341) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((844039312839 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-255472314937 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082P00LogValue.lo) - (1 : Rat)) = N3.frac (-255472314937) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5006365377294567445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5504556945230558242493767352320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (10779452576006714108511 : Int) * (-255472314937 : Int) * (5504556945230558242493767352320000 : Int) = (-2753851703346043196556043384128807 : Int) * 5006365377294567445000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G006082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082P00LogValue.lo) - (1 : Rat))) = N3.frac (-2753851703346043196556043384128807) (5504556945230558242493767352320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1001273075458913489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8600870226922747253896511488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (81707619070000000 : Int) * (1685457592339 : Int) * (8600870226922747253896511488 : Int) = (1075896304011518455505703125 : Int) * 1001273075458913489 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G006082Y * q11EdgeS001G006082P00AtanValue.lo) = N3.frac (1075896304011518455505703125) (8600870226922747253896511488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5504556945230558242493767352320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8600870226922747253896511488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5504556945230558242493767352320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2753851703346043196556043384128807 : Int) * 8600870226922747253896511488 + (1075896304011518455505703125 : Int) * 5504556945230558242493767352320000) * (5504556945230558242493767352320000 : Int) = (-2065278068778671385032393384128807 : Int) * 5504556945230558242493767352320000 * 8600870226922747253896511488 := rfl
  have hBridge57 : ((q11EdgeS001G006082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G006082Y * q11EdgeS001G006082P00AtanValue.lo)) = N3.frac (-2065278068778671385032393384128807) (5504556945230558242493767352320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((105504914105 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-31934039367 : Int) * 137438953472 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082P00LogValue.hi) - (1 : Rat)) = N3.frac (-31934039367) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5006365377294567445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (688069618153819780311720919040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (10779452576006714108511 : Int) * (-31934039367 : Int) * (688069618153819780311720919040000 : Int) = (-344231462916907967997504583752537 : Int) * 5006365377294567445000 * 137438953472 := rfl
  have hBridge67 : (q11EdgeS001G006082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082P00LogValue.hi) - (1 : Rat))) = N3.frac (-344231462916907967997504583752537) (688069618153819780311720919040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1001273075458913489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8600870226922747253896511488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (81707619070000000 : Int) * (1685457592341 : Int) * (8600870226922747253896511488 : Int) = (1075896304012795137053671875 : Int) * 1001273075458913489 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G006082Y * q11EdgeS001G006082P00AtanValue.hi) = N3.frac (1075896304012795137053671875) (8600870226922747253896511488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (688069618153819780311720919040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8600870226922747253896511488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (688069618153819780311720919040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-344231462916907967997504583752537 : Int) * 8600870226922747253896511488 + (1075896304012795137053671875 : Int) * 688069618153819780311720919040000) * (688069618153819780311720919040000 : Int) = (-258159758595884357033210833752537 : Int) * 688069618153819780311720919040000 * 8600870226922747253896511488 := rfl
  have hBridge77 : ((q11EdgeS001G006082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G006082Y * q11EdgeS001G006082P00AtanValue.hi)) = N3.frac (-258159758595884357033210833752537) (688069618153819780311720919040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5504556945230558242493767352320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-412530431388 : Int) * 5504556945230558242493767352320000 ≤ (-2065278068778671385032393384128807 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2863022068453666481242354397216768 rfl
  have hInt80 : (-2065278068778671385032393384128807 : Int) * 1099511627776 < ((-412530431388 : Int)+1) * 5504556945230558242493767352320000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2641534876776891761251412955103231 rfl
  have hBridge81 : (rdn ((q11EdgeS001G006082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G006082Y * q11EdgeS001G006082P00AtanValue.lo))) = N3.frac (-412530431388) 1099511627776 := root129_rdn_cert (-412530431388 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (688069618153819780311720919040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-412530431385 : Int)-1) * 688069618153819780311720919040000 < (-258159758595884357033210833752537 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 575553299853182372561501749772287 rfl
  have hInt84 : (-258159758595884357033210833752537 : Int) * 1099511627776 ≤ (-412530431385 : Int) * 688069618153819780311720919040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 112516318300637407750219169267712 rfl
  have hBridge85 : (rup ((q11EdgeS001G006082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G006082Y * q11EdgeS001G006082P00AtanValue.hi))) = N3.frac (-412530431385) 1099511627776 := root129_rup_cert (-412530431385 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G006082P00.g.lo = N3.frac (-103132607847) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-412530431388 : Int) * 274877906944 = (-103132607847 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G006082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G006082Y * q11EdgeS001G006082P00AtanValue.lo))) = q11EdgeS001G006082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G006082P00.g.hi = N3.frac (-412530431385) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-412530431385 : Int) * 1099511627776 = (-412530431385 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G006082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G006082Y * q11EdgeS001G006082P00AtanValue.hi))) = q11EdgeS001G006082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G006082P00.l.lo = N3.frac (844039312839) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (844039312839 : Int) * 1099511627776 = (844039312839 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082P00LogValue.lo) = q11EdgeS001G006082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G006082P00.l.hi = N3.frac (105504914105) (137438953472) := rfl
  have hInt102 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (105504914105 : Int) * 137438953472 = (105504914105 : Int) * 137438953472 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082P00LogValue.hi) = q11EdgeS001G006082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G006082P00.a.lo = N3.frac (1685457592339) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1685457592339 : Int) * 1099511627776 = (1685457592339 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G006082P00AtanValue.lo = q11EdgeS001G006082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G006082P00.a.hi = N3.frac (1685457592341) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1685457592341 : Int) * 1099511627776 = (1685457592341 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G006082P00AtanValue.hi = q11EdgeS001G006082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G006082P00_exact : edge (q11EdgeS001G006082X - pinnedEdge 0) q11EdgeS001G006082Y = q11EdgeS001G006082P00 := by
  rw [q11EdgeS001G006082P00U_exact]
  exact q11EdgeS001G006082P00AtU_exact

end Li2Lean.P0.Q11Data
end
