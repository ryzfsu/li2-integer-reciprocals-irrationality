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
def q11EdgeS001G006082F03U : Rat := ((29553322740861342027261 : Rat) / 5006365377294567445000)
def q11EdgeS001G006082F03LogArgument : Rat := ((873565788400864351134704832518206089267162121 : Rat) / 25063694290973776644765473509653828025000000)
def q11EdgeS001G006082F03AtanArgument : Rat := ((29553322740861342027261 : Rat) / 408538095350000000000)
theorem q11EdgeS001G006082F03U_exact : q11EdgeS001G006082X + frequencyEdge 3 = q11EdgeS001G006082F03U := by
  have hBridge1 : q11EdgeS001G006082X = N3.frac (12031043920330355969761) (5006365377294567445000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5006365377294567445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5006365377294567445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031043920330355969761 : Int) * 2 + (7 : Int) * 5006365377294567445000) * (5006365377294567445000 : Int) = (29553322740861342027261 : Int) * 5006365377294567445000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G006082X + frequencyEdge 3) = N3.frac (29553322740861342027261) (5006365377294567445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G006082F03U = N3.frac (29553322740861342027261) (5006365377294567445000) := rfl
  have hInt9 : (5006365377294567445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5006365377294567445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (29553322740861342027261 : Int) * 5006365377294567445000 = (29553322740861342027261 : Int) * 5006365377294567445000 := rfl
  have hBridge12 : (q11EdgeS001G006082X + frequencyEdge 3) = q11EdgeS001G006082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G006082F03LogArgument_exact : q11EdgeS001G006082F03U ^ 2 + q11EdgeS001G006082Y ^ 2 = q11EdgeS001G006082F03LogArgument := by
  have hBridge1 : q11EdgeS001G006082F03U = N3.frac (29553322740861342027261) (5006365377294567445000) := rfl
  have hInt2 : (5006365377294567445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5006365377294567445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25063694290973776644765473509653828025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29553322740861342027261 : Int) * (29553322740861342027261 : Int) * (25063694290973776644765473509653828025000000 : Int) = (873398885025512145443082332518206089267162121 : Int) * 5006365377294567445000 * 5006365377294567445000 := rfl
  have hBridge6 : (q11EdgeS001G006082F03U * q11EdgeS001G006082F03U) = N3.frac (873398885025512145443082332518206089267162121) (25063694290973776644765473509653828025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082F03U ^ 2) = (q11EdgeS001G006082F03U * q11EdgeS001G006082F03U) := pow_two q11EdgeS001G006082F03U
  have hBridge8 : (q11EdgeS001G006082F03U ^ 2) = N3.frac (873398885025512145443082332518206089267162121) (25063694290973776644765473509653828025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((873398885025512145443082332518206089267162121 : Int) * 1002547771638951065790618940386153121 + (6676135014088227664900000000000000 : Int) * 25063694290973776644765473509653828025000000) * (25063694290973776644765473509653828025000000 : Int) = (873565788400864351134704832518206089267162121 : Int) * 25063694290973776644765473509653828025000000 * 1002547771638951065790618940386153121 := rfl
  have hBridge21 : ((q11EdgeS001G006082F03U ^ 2) + (q11EdgeS001G006082Y ^ 2)) = N3.frac (873565788400864351134704832518206089267162121) (25063694290973776644765473509653828025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G006082F03LogArgument = N3.frac (873565788400864351134704832518206089267162121) (25063694290973776644765473509653828025000000) := rfl
  have hInt23 : (25063694290973776644765473509653828025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25063694290973776644765473509653828025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (873565788400864351134704832518206089267162121 : Int) * 25063694290973776644765473509653828025000000 = (873565788400864351134704832518206089267162121 : Int) * 25063694290973776644765473509653828025000000 := rfl
  have hBridge26 : ((q11EdgeS001G006082F03U ^ 2) + (q11EdgeS001G006082Y ^ 2)) = q11EdgeS001G006082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G006082F03AtanArgument_exact : q11EdgeS001G006082F03U / q11EdgeS001G006082Y = q11EdgeS001G006082F03AtanArgument := by
  have hBridge1 : q11EdgeS001G006082F03U = N3.frac (29553322740861342027261) (5006365377294567445000) := rfl
  have hBridge2 : q11EdgeS001G006082Y = N3.frac (81707619070000000) (1001273075458913489) := rfl
  have hInt3 : (5006365377294567445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001273075458913489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (408538095350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (81707619070000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29553322740861342027261 : Int) * 1001273075458913489 * (408538095350000000000 : Int) = (29553322740861342027261 : Int) * 5006365377294567445000 * (81707619070000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G006082F03U / q11EdgeS001G006082Y) = N3.frac (29553322740861342027261) (408538095350000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G006082F03AtanArgument = N3.frac (29553322740861342027261) (408538095350000000000) := rfl
  have hInt10 : (408538095350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (408538095350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (29553322740861342027261 : Int) * 408538095350000000000 = (29553322740861342027261 : Int) * 408538095350000000000 := rfl
  have hBridge13 : (q11EdgeS001G006082F03U / q11EdgeS001G006082Y) = q11EdgeS001G006082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G006082F03LogK : Int := 5
def q11EdgeS001G006082F03LogDown : Rat := ((1197568546289 : Rat) / 1099511627776)
def q11EdgeS001G006082F03LogUp : Rat := ((598784273145 : Rat) / 549755813888)
def q11EdgeS001G006082F03LogY : Rat := ((98056918513 : Rat) / 2297080174065)
theorem q11EdgeS001G006082F03LogK_exact : logRed q11EdgeS001G006082F03LogArgument = q11EdgeS001G006082F03LogK := by
  have hBridge1 : q11EdgeS001G006082F03LogArgument = N3.frac (873565788400864351134704832518206089267162121) (25063694290973776644765473509653828025000000) := rfl
  have hInt2 : (25063694290973776644765473509653828025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-9274848185178164055686605333353217722235719 : Int) * 873565788400864351134704832518206089267162121 + (323263999836661823175671744407142082368251942 : Int) * 25063694290973776644765473509653828025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G006082F03LogArgument.num = (873565788400864351134704832518206089267162121 : Int) ∧ q11EdgeS001G006082F03LogArgument.den = (25063694290973776644765473509653828025000000 : Nat) := N3.canonical hInt2 (-9274848185178164055686605333353217722235719) (323263999836661823175671744407142082368251942) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 873565788400864351134704832518206089267162121 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (873565788400864351134704832518206089267162121 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 873565788400864351134704832518206089267162121 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25063694290973776644765473509653828025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25063694290973776644765473509653828025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25063694290973776644765473509653828025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (25063694290973776644765473509653828025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (802038217311160852632495152308922496800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (873565788400864351134704832518206089267162121 : Int) * 1 * (802038217311160852632495152308922496800000000 : Int) = (873565788400864351134704832518206089267162121 : Int) * 25063694290973776644765473509653828025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS001G006082F03LogArgument / pow2z (5 : Int)) = N3.frac (873565788400864351134704832518206089267162121) (802038217311160852632495152308922496800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (802038217311160852632495152308922496800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 802038217311160852632495152308922496799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (873565788400864351134704832518206089267162121 : Int) * 3 ≤ (4 : Int) * 802038217311160852632495152308922496800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 587455504042050357125866111681071719398513637 rfl
  have hBridge42 : (q11EdgeS001G006082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (802038217311160852632495152308922496800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 802038217311160852632495152308922496799999999 rfl
  have hInt45 : (2 : Int) * 802038217311160852632495152308922496800000000 ≤ (873565788400864351134704832518206089267162121 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1016620930580271348139124192936773274201486363 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G006082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS001G006082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G006082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 873565788400864351134704832518206089267162121 : Int) - (Nat.log2 25063694290973776644765473509653828025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G006082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS001G006082F03LogDown_exact : rdn (q11EdgeS001G006082F03LogArgument / pow2z q11EdgeS001G006082F03LogK) = q11EdgeS001G006082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G006082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G006082F03LogK]
  have hBridge8 : pow2z q11EdgeS001G006082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082F03LogArgument = N3.frac (873565788400864351134704832518206089267162121) (25063694290973776644765473509653828025000000) := rfl
  have hInt10 : (25063694290973776644765473509653828025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (802038217311160852632495152308922496800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (873565788400864351134704832518206089267162121 : Int) * 1 * (802038217311160852632495152308922496800000000 : Int) = (873565788400864351134704832518206089267162121 : Int) * 25063694290973776644765473509653828025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G006082F03LogArgument / pow2z q11EdgeS001G006082F03LogK) = N3.frac (873565788400864351134704832518206089267162121) (802038217311160852632495152308922496800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (802038217311160852632495152308922496800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1197568546289 : Int) * 802038217311160852632495152308922496800000000 ≤ (873565788400864351134704832518206089267162121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 511166059346364733950278028828332229598672896 rfl
  have hInt18 : (873565788400864351134704832518206089267162121 : Int) * 1099511627776 < ((1197568546289 : Int)+1) * 802038217311160852632495152308922496800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 290872157964796118682217123480590267201327103 rfl
  have hBridge19 : (rdn (q11EdgeS001G006082F03LogArgument / pow2z q11EdgeS001G006082F03LogK)) = N3.frac (1197568546289) 1099511627776 := root129_rdn_cert (1197568546289 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G006082F03LogDown = N3.frac (1197568546289) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1197568546289 : Int) * 1099511627776 = (1197568546289 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G006082F03LogArgument / pow2z q11EdgeS001G006082F03LogK)) = q11EdgeS001G006082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G006082F03LogUp_exact : rup (q11EdgeS001G006082F03LogArgument / pow2z q11EdgeS001G006082F03LogK) = q11EdgeS001G006082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G006082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G006082F03LogK]
  have hBridge8 : pow2z q11EdgeS001G006082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082F03LogArgument = N3.frac (873565788400864351134704832518206089267162121) (25063694290973776644765473509653828025000000) := rfl
  have hInt10 : (25063694290973776644765473509653828025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (802038217311160852632495152308922496800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (873565788400864351134704832518206089267162121 : Int) * 1 * (802038217311160852632495152308922496800000000 : Int) = (873565788400864351134704832518206089267162121 : Int) * 25063694290973776644765473509653828025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G006082F03LogArgument / pow2z q11EdgeS001G006082F03LogK) = N3.frac (873565788400864351134704832518206089267162121) (802038217311160852632495152308922496800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (802038217311160852632495152308922496800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1197568546290 : Int)-1) * 802038217311160852632495152308922496800000000 < (873565788400864351134704832518206089267162121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 511166059346364733950278028828332229598672895 rfl
  have hInt18 : (873565788400864351134704832518206089267162121 : Int) * 1099511627776 ≤ (1197568546290 : Int) * 802038217311160852632495152308922496800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 290872157964796118682217123480590267201327104 rfl
  have hBridge19 : (rup (q11EdgeS001G006082F03LogArgument / pow2z q11EdgeS001G006082F03LogK)) = N3.frac (1197568546290) 1099511627776 := root129_rup_cert (1197568546290 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G006082F03LogUp = N3.frac (598784273145) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1197568546290 : Int) * 549755813888 = (598784273145 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G006082F03LogArgument / pow2z q11EdgeS001G006082F03LogK)) = q11EdgeS001G006082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G006082F03LogY_exact : logCoordinate q11EdgeS001G006082F03LogDown = q11EdgeS001G006082F03LogY := by
  have hBridge1 : q11EdgeS001G006082F03LogDown = N3.frac (1197568546289) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1197568546289 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (98056918513 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G006082F03LogDown - (1 : Rat)) = N3.frac (98056918513) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1197568546289 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2297080174065 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G006082F03LogDown + (1 : Rat)) = N3.frac (2297080174065) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2297080174065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2297080174065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (98056918513 : Int) * 1099511627776 * (2297080174065 : Int) = (98056918513 : Int) * 1099511627776 * (2297080174065 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G006082F03LogDown - (1 : Rat)) / (q11EdgeS001G006082F03LogDown + (1 : Rat))) = N3.frac (98056918513) (2297080174065) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G006082F03LogDown = ((q11EdgeS001G006082F03LogDown - (1 : Rat)) / (q11EdgeS001G006082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G006082F03LogDown = N3.frac (98056918513) (2297080174065) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G006082F03LogY = N3.frac (98056918513) (2297080174065) := rfl
  have hInt23 : (2297080174065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2297080174065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (98056918513 : Int) * 2297080174065 = (98056918513 : Int) * 2297080174065 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G006082F03LogDown = q11EdgeS001G006082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G006082F03LogH0 : Rat := ((105049746577046800562742250329328255480628582436448650823450575128389898458869734244363914970294384293909158536541299022955956 : Rat) / 104985907130030788465744526628357126254306603714515507895146514737683447087246392863545524302333570780015121835509050693359375)
def q11EdgeS001G006082F03LogH1 : Rat := ((6639458092671900785241081534777962057989271285060339318554894501780582757967618956384770839139079749 : Rat) / 19896592173695267983853500810697125295092791072417316176650178834469180172305646193935403209780859375)
def q11EdgeS001G006082F03LogH2 : Rat := ((755130647092739221049341660887719769181808893943699612233962559245413857696 : Rat) / 3770738291912263193435202460793429474401780838257606845729911719329172359375)
def q11EdgeS001G006082F03LogH3 : Rat := ((102233221817858095271287302661114023946828523523709 : Rat) / 714618219138614749315787552532774793051899092499375)
def q11EdgeS001G006082F03LogH4 : Rat := ((2152921741493399399409148 : Rat) / 19347450195635799228288825)
def q11EdgeS001G006082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G006082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G006082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G006082F03LogP1 : Rat := ((9615159268265122131169 : Rat) / 5276577326082490698624225)
def q11EdgeS001G006082F03LogP2 : Rat := ((92451287754104678857393333793019592441306561 : Rat) / 27842268278127847375939774774004212716307756850625)
def q11EdgeS001G006082F03LogP3 : Rat := ((888933856311925390396515867827556384454910666712168346999182299809 : Rat) / 146911881503075189354618277693250499002666785906140526457009547506331390625)
def q11EdgeS001G006082F03LogP4 : Rat := ((8547240607392265754849273023382838408614972695981762788371668416891588097037704781646721 : Rat) / 775191902871244207163123408208978907601017833990285045843513461083214811908012189374106618562890625)
def q11EdgeS001G006082F03LogP5 : Rat := ((82183079744259756029704058966335135197070223850008342844310800680508557704417076671413935192418668468780746849 : Rat) / 4090360018053147602561475063442485438479478066799305502408305769000653782619989332345929518272736523896693058526326650390625)
def q11EdgeS001G006082F03LogP6 : Rat := ((790203400897590816236257887880290913365667183567173360128862580289006256208359863591949759361697858702595454201268560079602361436481 : Rat) / 21583100926773605958120940569976578897867883561739922483795522147840541729671883947057506380745756770370107402771737024439705679194070882246337890625)
theorem q11EdgeS001G006082F03LogH6_exact : hsum (q11EdgeS001G006082F03LogY ^ 2) 6 0 = q11EdgeS001G006082F03LogH6 := by
  have hBridge1 : q11EdgeS001G006082F03LogY = N3.frac (98056918513) (2297080174065) := rfl
  have hInt2 : (2297080174065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2297080174065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5276577326082490698624225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (98056918513 : Int) * (98056918513 : Int) * (5276577326082490698624225 : Int) = (9615159268265122131169 : Int) * 2297080174065 * 2297080174065 := rfl
  have hBridge6 : (q11EdgeS001G006082F03LogY * q11EdgeS001G006082F03LogY) = N3.frac (9615159268265122131169) (5276577326082490698624225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082F03LogY ^ 2) = (q11EdgeS001G006082F03LogY * q11EdgeS001G006082F03LogY) := pow_two q11EdgeS001G006082F03LogY
  have hBridge8 : (q11EdgeS001G006082F03LogY ^ 2) = N3.frac (9615159268265122131169) (5276577326082490698624225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G006082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G006082F03LogH5_exact : hsum (q11EdgeS001G006082F03LogY ^ 2) 5 1 = q11EdgeS001G006082F03LogH5 := by
  have hBridge1 : q11EdgeS001G006082F03LogY = N3.frac (98056918513) (2297080174065) := rfl
  have hInt2 : (2297080174065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2297080174065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5276577326082490698624225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (98056918513 : Int) * (98056918513 : Int) * (5276577326082490698624225 : Int) = (9615159268265122131169 : Int) * 2297080174065 * 2297080174065 := rfl
  have hBridge6 : (q11EdgeS001G006082F03LogY * q11EdgeS001G006082F03LogY) = N3.frac (9615159268265122131169) (5276577326082490698624225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082F03LogY ^ 2) = (q11EdgeS001G006082F03LogY * q11EdgeS001G006082F03LogY) := pow_two q11EdgeS001G006082F03LogY
  have hBridge8 : (q11EdgeS001G006082F03LogY ^ 2) = N3.frac (9615159268265122131169) (5276577326082490698624225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G006082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5276577326082490698624225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9615159268265122131169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5276577326082490698624225 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G006082F03LogY ^ 2) * q11EdgeS001G006082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G006082F03LogY ^ 2) * q11EdgeS001G006082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G006082F03LogY ^ 2) * q11EdgeS001G006082F03LogH6)) = q11EdgeS001G006082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G006082F03LogY ^ 2) 5 0 q11EdgeS001G006082F03LogH6 q11EdgeS001G006082F03LogH5 q11EdgeS001G006082F03LogH6_exact hBridge32
theorem q11EdgeS001G006082F03LogH4_exact : hsum (q11EdgeS001G006082F03LogY ^ 2) 4 2 = q11EdgeS001G006082F03LogH4 := by
  have hBridge1 : q11EdgeS001G006082F03LogY = N3.frac (98056918513) (2297080174065) := rfl
  have hInt2 : (2297080174065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2297080174065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5276577326082490698624225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (98056918513 : Int) * (98056918513 : Int) * (5276577326082490698624225 : Int) = (9615159268265122131169 : Int) * 2297080174065 * 2297080174065 := rfl
  have hBridge6 : (q11EdgeS001G006082F03LogY * q11EdgeS001G006082F03LogY) = N3.frac (9615159268265122131169) (5276577326082490698624225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082F03LogY ^ 2) = (q11EdgeS001G006082F03LogY * q11EdgeS001G006082F03LogY) := pow_two q11EdgeS001G006082F03LogY
  have hBridge8 : (q11EdgeS001G006082F03LogY ^ 2) = N3.frac (9615159268265122131169) (5276577326082490698624225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082F03LogH4 = N3.frac (2152921741493399399409148) (19347450195635799228288825) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G006082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5276577326082490698624225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (58042350586907397684866475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9615159268265122131169 : Int) * (1 : Int) * (58042350586907397684866475 : Int) = (9615159268265122131169 : Int) * 5276577326082490698624225 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G006082F03LogY ^ 2) * q11EdgeS001G006082F03LogH5) = N3.frac (9615159268265122131169) (58042350586907397684866475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (58042350586907397684866475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19347450195635799228288825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 58042350586907397684866475 + (9615159268265122131169 : Int) * 9) * (19347450195635799228288825 : Int) = (2152921741493399399409148 : Int) * 9 * 58042350586907397684866475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G006082F03LogY ^ 2) * q11EdgeS001G006082F03LogH5)) = N3.frac (2152921741493399399409148) (19347450195635799228288825) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19347450195635799228288825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19347450195635799228288825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2152921741493399399409148 : Int) * 19347450195635799228288825 = (2152921741493399399409148 : Int) * 19347450195635799228288825 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G006082F03LogY ^ 2) * q11EdgeS001G006082F03LogH5)) = q11EdgeS001G006082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G006082F03LogY ^ 2) 4 1 q11EdgeS001G006082F03LogH5 q11EdgeS001G006082F03LogH4 q11EdgeS001G006082F03LogH5_exact hBridge32
theorem q11EdgeS001G006082F03LogH3_exact : hsum (q11EdgeS001G006082F03LogY ^ 2) 3 3 = q11EdgeS001G006082F03LogH3 := by
  have hBridge1 : q11EdgeS001G006082F03LogY = N3.frac (98056918513) (2297080174065) := rfl
  have hInt2 : (2297080174065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2297080174065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5276577326082490698624225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (98056918513 : Int) * (98056918513 : Int) * (5276577326082490698624225 : Int) = (9615159268265122131169 : Int) * 2297080174065 * 2297080174065 := rfl
  have hBridge6 : (q11EdgeS001G006082F03LogY * q11EdgeS001G006082F03LogY) = N3.frac (9615159268265122131169) (5276577326082490698624225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082F03LogY ^ 2) = (q11EdgeS001G006082F03LogY * q11EdgeS001G006082F03LogY) := pow_two q11EdgeS001G006082F03LogY
  have hBridge8 : (q11EdgeS001G006082F03LogY ^ 2) = N3.frac (9615159268265122131169) (5276577326082490698624225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082F03LogH3 = N3.frac (102233221817858095271287302661114023946828523523709) (714618219138614749315787552532774793051899092499375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G006082F03LogH4 = N3.frac (2152921741493399399409148) (19347450195635799228288825) := rfl
  have hInt19 : (5276577326082490698624225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19347450195635799228288825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (102088317019802107045112507504682113293128441785625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9615159268265122131169 : Int) * (2152921741493399399409148 : Int) * (102088317019802107045112507504682113293128441785625 : Int) = (20700685436569746596399308061701521957154534012 : Int) * 5276577326082490698624225 * 19347450195635799228288825 := rfl
  have hBridge23 : ((q11EdgeS001G006082F03LogY ^ 2) * q11EdgeS001G006082F03LogH4) = N3.frac (20700685436569746596399308061701521957154534012) (102088317019802107045112507504682113293128441785625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (102088317019802107045112507504682113293128441785625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (714618219138614749315787552532774793051899092499375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 102088317019802107045112507504682113293128441785625 + (20700685436569746596399308061701521957154534012 : Int) * 7) * (714618219138614749315787552532774793051899092499375 : Int) = (102233221817858095271287302661114023946828523523709 : Int) * 7 * 102088317019802107045112507504682113293128441785625 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G006082F03LogY ^ 2) * q11EdgeS001G006082F03LogH4)) = N3.frac (102233221817858095271287302661114023946828523523709) (714618219138614749315787552532774793051899092499375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (714618219138614749315787552532774793051899092499375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (714618219138614749315787552532774793051899092499375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (102233221817858095271287302661114023946828523523709 : Int) * 714618219138614749315787552532774793051899092499375 = (102233221817858095271287302661114023946828523523709 : Int) * 714618219138614749315787552532774793051899092499375 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G006082F03LogY ^ 2) * q11EdgeS001G006082F03LogH4)) = q11EdgeS001G006082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G006082F03LogY ^ 2) 3 2 q11EdgeS001G006082F03LogH4 q11EdgeS001G006082F03LogH3 q11EdgeS001G006082F03LogH4_exact hBridge32
theorem q11EdgeS001G006082F03LogH2_exact : hsum (q11EdgeS001G006082F03LogY ^ 2) 2 4 = q11EdgeS001G006082F03LogH2 := by
  have hBridge1 : q11EdgeS001G006082F03LogY = N3.frac (98056918513) (2297080174065) := rfl
  have hInt2 : (2297080174065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2297080174065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5276577326082490698624225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (98056918513 : Int) * (98056918513 : Int) * (5276577326082490698624225 : Int) = (9615159268265122131169 : Int) * 2297080174065 * 2297080174065 := rfl
  have hBridge6 : (q11EdgeS001G006082F03LogY * q11EdgeS001G006082F03LogY) = N3.frac (9615159268265122131169) (5276577326082490698624225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082F03LogY ^ 2) = (q11EdgeS001G006082F03LogY * q11EdgeS001G006082F03LogY) := pow_two q11EdgeS001G006082F03LogY
  have hBridge8 : (q11EdgeS001G006082F03LogY ^ 2) = N3.frac (9615159268265122131169) (5276577326082490698624225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082F03LogH2 = N3.frac (755130647092739221049341660887719769181808893943699612233962559245413857696) (3770738291912263193435202460793429474401780838257606845729911719329172359375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G006082F03LogH3 = N3.frac (102233221817858095271287302661114023946828523523709) (714618219138614749315787552532774793051899092499375) := rfl
  have hInt19 : (5276577326082490698624225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (714618219138614749315787552532774793051899092499375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3770738291912263193435202460793429474401780838257606845729911719329172359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9615159268265122131169 : Int) * (102233221817858095271287302661114023946828523523709 : Int) * (3770738291912263193435202460793429474401780838257606845729911719329172359375 : Int) = (982988710286582362301168729033874301452726292178243087980215379579385821 : Int) * 5276577326082490698624225 * 714618219138614749315787552532774793051899092499375 := rfl
  have hBridge23 : ((q11EdgeS001G006082F03LogY ^ 2) * q11EdgeS001G006082F03LogH3) = N3.frac (982988710286582362301168729033874301452726292178243087980215379579385821) (3770738291912263193435202460793429474401780838257606845729911719329172359375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3770738291912263193435202460793429474401780838257606845729911719329172359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3770738291912263193435202460793429474401780838257606845729911719329172359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3770738291912263193435202460793429474401780838257606845729911719329172359375 + (982988710286582362301168729033874301452726292178243087980215379579385821 : Int) * 5) * (3770738291912263193435202460793429474401780838257606845729911719329172359375 : Int) = (755130647092739221049341660887719769181808893943699612233962559245413857696 : Int) * 5 * 3770738291912263193435202460793429474401780838257606845729911719329172359375 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G006082F03LogY ^ 2) * q11EdgeS001G006082F03LogH3)) = N3.frac (755130647092739221049341660887719769181808893943699612233962559245413857696) (3770738291912263193435202460793429474401780838257606845729911719329172359375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3770738291912263193435202460793429474401780838257606845729911719329172359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3770738291912263193435202460793429474401780838257606845729911719329172359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (755130647092739221049341660887719769181808893943699612233962559245413857696 : Int) * 3770738291912263193435202460793429474401780838257606845729911719329172359375 = (755130647092739221049341660887719769181808893943699612233962559245413857696 : Int) * 3770738291912263193435202460793429474401780838257606845729911719329172359375 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G006082F03LogY ^ 2) * q11EdgeS001G006082F03LogH3)) = q11EdgeS001G006082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G006082F03LogY ^ 2) 2 3 q11EdgeS001G006082F03LogH3 q11EdgeS001G006082F03LogH2 q11EdgeS001G006082F03LogH3_exact hBridge32
theorem q11EdgeS001G006082F03LogH1_exact : hsum (q11EdgeS001G006082F03LogY ^ 2) 1 5 = q11EdgeS001G006082F03LogH1 := by
  have hBridge1 : q11EdgeS001G006082F03LogY = N3.frac (98056918513) (2297080174065) := rfl
  have hInt2 : (2297080174065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2297080174065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5276577326082490698624225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (98056918513 : Int) * (98056918513 : Int) * (5276577326082490698624225 : Int) = (9615159268265122131169 : Int) * 2297080174065 * 2297080174065 := rfl
  have hBridge6 : (q11EdgeS001G006082F03LogY * q11EdgeS001G006082F03LogY) = N3.frac (9615159268265122131169) (5276577326082490698624225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082F03LogY ^ 2) = (q11EdgeS001G006082F03LogY * q11EdgeS001G006082F03LogY) := pow_two q11EdgeS001G006082F03LogY
  have hBridge8 : (q11EdgeS001G006082F03LogY ^ 2) = N3.frac (9615159268265122131169) (5276577326082490698624225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082F03LogH1 = N3.frac (6639458092671900785241081534777962057989271285060339318554894501780582757967618956384770839139079749) (19896592173695267983853500810697125295092791072417316176650178834469180172305646193935403209780859375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G006082F03LogH2 = N3.frac (755130647092739221049341660887719769181808893943699612233962559245413857696) (3770738291912263193435202460793429474401780838257606845729911719329172359375) := rfl
  have hInt19 : (5276577326082490698624225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3770738291912263193435202460793429474401780838257606845729911719329172359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19896592173695267983853500810697125295092791072417316176650178834469180172305646193935403209780859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9615159268265122131169 : Int) * (755130647092739221049341660887719769181808893943699612233962559245413857696 : Int) * (19896592173695267983853500810697125295092791072417316176650178834469180172305646193935403209780859375 : Int) = (7260701440144790623247931212253626291674260921233926338168223624189367199070225072969769212126624 : Int) * 5276577326082490698624225 * 3770738291912263193435202460793429474401780838257606845729911719329172359375 := rfl
  have hBridge23 : ((q11EdgeS001G006082F03LogY ^ 2) * q11EdgeS001G006082F03LogH2) = N3.frac (7260701440144790623247931212253626291674260921233926338168223624189367199070225072969769212126624) (19896592173695267983853500810697125295092791072417316176650178834469180172305646193935403209780859375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19896592173695267983853500810697125295092791072417316176650178834469180172305646193935403209780859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19896592173695267983853500810697125295092791072417316176650178834469180172305646193935403209780859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 19896592173695267983853500810697125295092791072417316176650178834469180172305646193935403209780859375 + (7260701440144790623247931212253626291674260921233926338168223624189367199070225072969769212126624 : Int) * 3) * (19896592173695267983853500810697125295092791072417316176650178834469180172305646193935403209780859375 : Int) = (6639458092671900785241081534777962057989271285060339318554894501780582757967618956384770839139079749 : Int) * 3 * 19896592173695267983853500810697125295092791072417316176650178834469180172305646193935403209780859375 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G006082F03LogY ^ 2) * q11EdgeS001G006082F03LogH2)) = N3.frac (6639458092671900785241081534777962057989271285060339318554894501780582757967618956384770839139079749) (19896592173695267983853500810697125295092791072417316176650178834469180172305646193935403209780859375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19896592173695267983853500810697125295092791072417316176650178834469180172305646193935403209780859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19896592173695267983853500810697125295092791072417316176650178834469180172305646193935403209780859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6639458092671900785241081534777962057989271285060339318554894501780582757967618956384770839139079749 : Int) * 19896592173695267983853500810697125295092791072417316176650178834469180172305646193935403209780859375 = (6639458092671900785241081534777962057989271285060339318554894501780582757967618956384770839139079749 : Int) * 19896592173695267983853500810697125295092791072417316176650178834469180172305646193935403209780859375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G006082F03LogY ^ 2) * q11EdgeS001G006082F03LogH2)) = q11EdgeS001G006082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G006082F03LogY ^ 2) 1 4 q11EdgeS001G006082F03LogH2 q11EdgeS001G006082F03LogH1 q11EdgeS001G006082F03LogH2_exact hBridge32
theorem q11EdgeS001G006082F03LogH0_exact : hsum (q11EdgeS001G006082F03LogY ^ 2) 0 6 = q11EdgeS001G006082F03LogH0 := by
  have hBridge1 : q11EdgeS001G006082F03LogY = N3.frac (98056918513) (2297080174065) := rfl
  have hInt2 : (2297080174065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2297080174065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5276577326082490698624225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (98056918513 : Int) * (98056918513 : Int) * (5276577326082490698624225 : Int) = (9615159268265122131169 : Int) * 2297080174065 * 2297080174065 := rfl
  have hBridge6 : (q11EdgeS001G006082F03LogY * q11EdgeS001G006082F03LogY) = N3.frac (9615159268265122131169) (5276577326082490698624225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082F03LogY ^ 2) = (q11EdgeS001G006082F03LogY * q11EdgeS001G006082F03LogY) := pow_two q11EdgeS001G006082F03LogY
  have hBridge8 : (q11EdgeS001G006082F03LogY ^ 2) = N3.frac (9615159268265122131169) (5276577326082490698624225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082F03LogH0 = N3.frac (105049746577046800562742250329328255480628582436448650823450575128389898458869734244363914970294384293909158536541299022955956) (104985907130030788465744526628357126254306603714515507895146514737683447087246392863545524302333570780015121835509050693359375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G006082F03LogH1 = N3.frac (6639458092671900785241081534777962057989271285060339318554894501780582757967618956384770839139079749) (19896592173695267983853500810697125295092791072417316176650178834469180172305646193935403209780859375) := rfl
  have hInt19 : (5276577326082490698624225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19896592173695267983853500810697125295092791072417316176650178834469180172305646193935403209780859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (104985907130030788465744526628357126254306603714515507895146514737683447087246392863545524302333570780015121835509050693359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9615159268265122131169 : Int) * (6639458092671900785241081534777962057989271285060339318554894501780582757967618956384770839139079749 : Int) * (104985907130030788465744526628357126254306603714515507895146514737683447087246392863545524302333570780015121835509050693359375 : Int) = (63839447016012096997723700971129226321978721933142928304060390706451371623341380818390667960813513894036701032248329596581 : Int) * 5276577326082490698624225 * 19896592173695267983853500810697125295092791072417316176650178834469180172305646193935403209780859375 := rfl
  have hBridge23 : ((q11EdgeS001G006082F03LogY ^ 2) * q11EdgeS001G006082F03LogH1) = N3.frac (63839447016012096997723700971129226321978721933142928304060390706451371623341380818390667960813513894036701032248329596581) (104985907130030788465744526628357126254306603714515507895146514737683447087246392863545524302333570780015121835509050693359375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (104985907130030788465744526628357126254306603714515507895146514737683447087246392863545524302333570780015121835509050693359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (104985907130030788465744526628357126254306603714515507895146514737683447087246392863545524302333570780015121835509050693359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 104985907130030788465744526628357126254306603714515507895146514737683447087246392863545524302333570780015121835509050693359375 + (63839447016012096997723700971129226321978721933142928304060390706451371623341380818390667960813513894036701032248329596581 : Int) * 1) * (104985907130030788465744526628357126254306603714515507895146514737683447087246392863545524302333570780015121835509050693359375 : Int) = (105049746577046800562742250329328255480628582436448650823450575128389898458869734244363914970294384293909158536541299022955956 : Int) * 1 * 104985907130030788465744526628357126254306603714515507895146514737683447087246392863545524302333570780015121835509050693359375 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G006082F03LogY ^ 2) * q11EdgeS001G006082F03LogH1)) = N3.frac (105049746577046800562742250329328255480628582436448650823450575128389898458869734244363914970294384293909158536541299022955956) (104985907130030788465744526628357126254306603714515507895146514737683447087246392863545524302333570780015121835509050693359375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (104985907130030788465744526628357126254306603714515507895146514737683447087246392863545524302333570780015121835509050693359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (104985907130030788465744526628357126254306603714515507895146514737683447087246392863545524302333570780015121835509050693359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (105049746577046800562742250329328255480628582436448650823450575128389898458869734244363914970294384293909158536541299022955956 : Int) * 104985907130030788465744526628357126254306603714515507895146514737683447087246392863545524302333570780015121835509050693359375 = (105049746577046800562742250329328255480628582436448650823450575128389898458869734244363914970294384293909158536541299022955956 : Int) * 104985907130030788465744526628357126254306603714515507895146514737683447087246392863545524302333570780015121835509050693359375 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G006082F03LogY ^ 2) * q11EdgeS001G006082F03LogH1)) = q11EdgeS001G006082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G006082F03LogY ^ 2) 0 5 q11EdgeS001G006082F03LogH1 q11EdgeS001G006082F03LogH0 q11EdgeS001G006082F03LogH1_exact hBridge32
theorem q11EdgeS001G006082F03LogP0_exact : (q11EdgeS001G006082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G006082F03LogP0 := by
  have hBridge1 : q11EdgeS001G006082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G006082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G006082F03LogP1_exact : (q11EdgeS001G006082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G006082F03LogP1 := by
  have hBridge1 : q11EdgeS001G006082F03LogP1 = N3.frac (9615159268265122131169) (5276577326082490698624225) := rfl
  have hBridge2 : q11EdgeS001G006082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G006082F03LogY = N3.frac (98056918513) (2297080174065) := rfl
  have hInt4 : (2297080174065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2297080174065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5276577326082490698624225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (98056918513 : Int) * (98056918513 : Int) * (5276577326082490698624225 : Int) = (9615159268265122131169 : Int) * 2297080174065 * 2297080174065 := rfl
  have hBridge8 : (q11EdgeS001G006082F03LogY * q11EdgeS001G006082F03LogY) = N3.frac (9615159268265122131169) (5276577326082490698624225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082F03LogY ^ 2) = (q11EdgeS001G006082F03LogY * q11EdgeS001G006082F03LogY) := pow_two q11EdgeS001G006082F03LogY
  have hBridge10 : (q11EdgeS001G006082F03LogY ^ 2) = N3.frac (9615159268265122131169) (5276577326082490698624225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5276577326082490698624225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5276577326082490698624225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (9615159268265122131169 : Int) * (5276577326082490698624225 : Int) = (9615159268265122131169 : Int) * 1 * 5276577326082490698624225 := rfl
  have hBridge15 : (q11EdgeS001G006082F03LogP0 * (q11EdgeS001G006082F03LogY ^ 2)) = N3.frac (9615159268265122131169) (5276577326082490698624225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5276577326082490698624225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5276577326082490698624225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9615159268265122131169 : Int) * 5276577326082490698624225 = (9615159268265122131169 : Int) * 5276577326082490698624225 := rfl
  have hBridge19 : (q11EdgeS001G006082F03LogP0 * (q11EdgeS001G006082F03LogY ^ 2)) = q11EdgeS001G006082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082F03LogY ^ 2) 0 q11EdgeS001G006082F03LogP0 q11EdgeS001G006082F03LogP1 q11EdgeS001G006082F03LogP0_exact hBridge19
theorem q11EdgeS001G006082F03LogP2_exact : (q11EdgeS001G006082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G006082F03LogP2 := by
  have hBridge1 : q11EdgeS001G006082F03LogP2 = N3.frac (92451287754104678857393333793019592441306561) (27842268278127847375939774774004212716307756850625) := rfl
  have hBridge2 : q11EdgeS001G006082F03LogP1 = N3.frac (9615159268265122131169) (5276577326082490698624225) := rfl
  have hBridge3 : q11EdgeS001G006082F03LogY = N3.frac (98056918513) (2297080174065) := rfl
  have hInt4 : (2297080174065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2297080174065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5276577326082490698624225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (98056918513 : Int) * (98056918513 : Int) * (5276577326082490698624225 : Int) = (9615159268265122131169 : Int) * 2297080174065 * 2297080174065 := rfl
  have hBridge8 : (q11EdgeS001G006082F03LogY * q11EdgeS001G006082F03LogY) = N3.frac (9615159268265122131169) (5276577326082490698624225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082F03LogY ^ 2) = (q11EdgeS001G006082F03LogY * q11EdgeS001G006082F03LogY) := pow_two q11EdgeS001G006082F03LogY
  have hBridge10 : (q11EdgeS001G006082F03LogY ^ 2) = N3.frac (9615159268265122131169) (5276577326082490698624225) := hBridge9.trans hBridge8
  have hInt11 : (5276577326082490698624225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5276577326082490698624225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (27842268278127847375939774774004212716307756850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9615159268265122131169 : Int) * (9615159268265122131169 : Int) * (27842268278127847375939774774004212716307756850625 : Int) = (92451287754104678857393333793019592441306561 : Int) * 5276577326082490698624225 * 5276577326082490698624225 := rfl
  have hBridge15 : (q11EdgeS001G006082F03LogP1 * (q11EdgeS001G006082F03LogY ^ 2)) = N3.frac (92451287754104678857393333793019592441306561) (27842268278127847375939774774004212716307756850625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (27842268278127847375939774774004212716307756850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (27842268278127847375939774774004212716307756850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (92451287754104678857393333793019592441306561 : Int) * 27842268278127847375939774774004212716307756850625 = (92451287754104678857393333793019592441306561 : Int) * 27842268278127847375939774774004212716307756850625 := rfl
  have hBridge19 : (q11EdgeS001G006082F03LogP1 * (q11EdgeS001G006082F03LogY ^ 2)) = q11EdgeS001G006082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082F03LogY ^ 2) 1 q11EdgeS001G006082F03LogP1 q11EdgeS001G006082F03LogP2 q11EdgeS001G006082F03LogP1_exact hBridge19
theorem q11EdgeS001G006082F03LogP3_exact : (q11EdgeS001G006082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G006082F03LogP3 := by
  have hBridge1 : q11EdgeS001G006082F03LogP3 = N3.frac (888933856311925390396515867827556384454910666712168346999182299809) (146911881503075189354618277693250499002666785906140526457009547506331390625) := rfl
  have hBridge2 : q11EdgeS001G006082F03LogP2 = N3.frac (92451287754104678857393333793019592441306561) (27842268278127847375939774774004212716307756850625) := rfl
  have hBridge3 : q11EdgeS001G006082F03LogY = N3.frac (98056918513) (2297080174065) := rfl
  have hInt4 : (2297080174065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2297080174065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5276577326082490698624225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (98056918513 : Int) * (98056918513 : Int) * (5276577326082490698624225 : Int) = (9615159268265122131169 : Int) * 2297080174065 * 2297080174065 := rfl
  have hBridge8 : (q11EdgeS001G006082F03LogY * q11EdgeS001G006082F03LogY) = N3.frac (9615159268265122131169) (5276577326082490698624225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082F03LogY ^ 2) = (q11EdgeS001G006082F03LogY * q11EdgeS001G006082F03LogY) := pow_two q11EdgeS001G006082F03LogY
  have hBridge10 : (q11EdgeS001G006082F03LogY ^ 2) = N3.frac (9615159268265122131169) (5276577326082490698624225) := hBridge9.trans hBridge8
  have hInt11 : (27842268278127847375939774774004212716307756850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5276577326082490698624225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (146911881503075189354618277693250499002666785906140526457009547506331390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (92451287754104678857393333793019592441306561 : Int) * (9615159268265122131169 : Int) * (146911881503075189354618277693250499002666785906140526457009547506331390625 : Int) = (888933856311925390396515867827556384454910666712168346999182299809 : Int) * 27842268278127847375939774774004212716307756850625 * 5276577326082490698624225 := rfl
  have hBridge15 : (q11EdgeS001G006082F03LogP2 * (q11EdgeS001G006082F03LogY ^ 2)) = N3.frac (888933856311925390396515867827556384454910666712168346999182299809) (146911881503075189354618277693250499002666785906140526457009547506331390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (146911881503075189354618277693250499002666785906140526457009547506331390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (146911881503075189354618277693250499002666785906140526457009547506331390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (888933856311925390396515867827556384454910666712168346999182299809 : Int) * 146911881503075189354618277693250499002666785906140526457009547506331390625 = (888933856311925390396515867827556384454910666712168346999182299809 : Int) * 146911881503075189354618277693250499002666785906140526457009547506331390625 := rfl
  have hBridge19 : (q11EdgeS001G006082F03LogP2 * (q11EdgeS001G006082F03LogY ^ 2)) = q11EdgeS001G006082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082F03LogY ^ 2) 2 q11EdgeS001G006082F03LogP2 q11EdgeS001G006082F03LogP3 q11EdgeS001G006082F03LogP2_exact hBridge19
theorem q11EdgeS001G006082F03LogP4_exact : (q11EdgeS001G006082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G006082F03LogP4 := by
  have hBridge1 : q11EdgeS001G006082F03LogP4 = N3.frac (8547240607392265754849273023382838408614972695981762788371668416891588097037704781646721) (775191902871244207163123408208978907601017833990285045843513461083214811908012189374106618562890625) := rfl
  have hBridge2 : q11EdgeS001G006082F03LogP3 = N3.frac (888933856311925390396515867827556384454910666712168346999182299809) (146911881503075189354618277693250499002666785906140526457009547506331390625) := rfl
  have hBridge3 : q11EdgeS001G006082F03LogY = N3.frac (98056918513) (2297080174065) := rfl
  have hInt4 : (2297080174065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2297080174065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5276577326082490698624225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (98056918513 : Int) * (98056918513 : Int) * (5276577326082490698624225 : Int) = (9615159268265122131169 : Int) * 2297080174065 * 2297080174065 := rfl
  have hBridge8 : (q11EdgeS001G006082F03LogY * q11EdgeS001G006082F03LogY) = N3.frac (9615159268265122131169) (5276577326082490698624225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082F03LogY ^ 2) = (q11EdgeS001G006082F03LogY * q11EdgeS001G006082F03LogY) := pow_two q11EdgeS001G006082F03LogY
  have hBridge10 : (q11EdgeS001G006082F03LogY ^ 2) = N3.frac (9615159268265122131169) (5276577326082490698624225) := hBridge9.trans hBridge8
  have hInt11 : (146911881503075189354618277693250499002666785906140526457009547506331390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5276577326082490698624225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (775191902871244207163123408208978907601017833990285045843513461083214811908012189374106618562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (888933856311925390396515867827556384454910666712168346999182299809 : Int) * (9615159268265122131169 : Int) * (775191902871244207163123408208978907601017833990285045843513461083214811908012189374106618562890625 : Int) = (8547240607392265754849273023382838408614972695981762788371668416891588097037704781646721 : Int) * 146911881503075189354618277693250499002666785906140526457009547506331390625 * 5276577326082490698624225 := rfl
  have hBridge15 : (q11EdgeS001G006082F03LogP3 * (q11EdgeS001G006082F03LogY ^ 2)) = N3.frac (8547240607392265754849273023382838408614972695981762788371668416891588097037704781646721) (775191902871244207163123408208978907601017833990285045843513461083214811908012189374106618562890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (775191902871244207163123408208978907601017833990285045843513461083214811908012189374106618562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (775191902871244207163123408208978907601017833990285045843513461083214811908012189374106618562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8547240607392265754849273023382838408614972695981762788371668416891588097037704781646721 : Int) * 775191902871244207163123408208978907601017833990285045843513461083214811908012189374106618562890625 = (8547240607392265754849273023382838408614972695981762788371668416891588097037704781646721 : Int) * 775191902871244207163123408208978907601017833990285045843513461083214811908012189374106618562890625 := rfl
  have hBridge19 : (q11EdgeS001G006082F03LogP3 * (q11EdgeS001G006082F03LogY ^ 2)) = q11EdgeS001G006082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082F03LogY ^ 2) 3 q11EdgeS001G006082F03LogP3 q11EdgeS001G006082F03LogP4 q11EdgeS001G006082F03LogP3_exact hBridge19
theorem q11EdgeS001G006082F03LogP5_exact : (q11EdgeS001G006082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G006082F03LogP5 := by
  have hBridge1 : q11EdgeS001G006082F03LogP5 = N3.frac (82183079744259756029704058966335135197070223850008342844310800680508557704417076671413935192418668468780746849) (4090360018053147602561475063442485438479478066799305502408305769000653782619989332345929518272736523896693058526326650390625) := rfl
  have hBridge2 : q11EdgeS001G006082F03LogP4 = N3.frac (8547240607392265754849273023382838408614972695981762788371668416891588097037704781646721) (775191902871244207163123408208978907601017833990285045843513461083214811908012189374106618562890625) := rfl
  have hBridge3 : q11EdgeS001G006082F03LogY = N3.frac (98056918513) (2297080174065) := rfl
  have hInt4 : (2297080174065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2297080174065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5276577326082490698624225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (98056918513 : Int) * (98056918513 : Int) * (5276577326082490698624225 : Int) = (9615159268265122131169 : Int) * 2297080174065 * 2297080174065 := rfl
  have hBridge8 : (q11EdgeS001G006082F03LogY * q11EdgeS001G006082F03LogY) = N3.frac (9615159268265122131169) (5276577326082490698624225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082F03LogY ^ 2) = (q11EdgeS001G006082F03LogY * q11EdgeS001G006082F03LogY) := pow_two q11EdgeS001G006082F03LogY
  have hBridge10 : (q11EdgeS001G006082F03LogY ^ 2) = N3.frac (9615159268265122131169) (5276577326082490698624225) := hBridge9.trans hBridge8
  have hInt11 : (775191902871244207163123408208978907601017833990285045843513461083214811908012189374106618562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5276577326082490698624225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4090360018053147602561475063442485438479478066799305502408305769000653782619989332345929518272736523896693058526326650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8547240607392265754849273023382838408614972695981762788371668416891588097037704781646721 : Int) * (9615159268265122131169 : Int) * (4090360018053147602561475063442485438479478066799305502408305769000653782619989332345929518272736523896693058526326650390625 : Int) = (82183079744259756029704058966335135197070223850008342844310800680508557704417076671413935192418668468780746849 : Int) * 775191902871244207163123408208978907601017833990285045843513461083214811908012189374106618562890625 * 5276577326082490698624225 := rfl
  have hBridge15 : (q11EdgeS001G006082F03LogP4 * (q11EdgeS001G006082F03LogY ^ 2)) = N3.frac (82183079744259756029704058966335135197070223850008342844310800680508557704417076671413935192418668468780746849) (4090360018053147602561475063442485438479478066799305502408305769000653782619989332345929518272736523896693058526326650390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4090360018053147602561475063442485438479478066799305502408305769000653782619989332345929518272736523896693058526326650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4090360018053147602561475063442485438479478066799305502408305769000653782619989332345929518272736523896693058526326650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (82183079744259756029704058966335135197070223850008342844310800680508557704417076671413935192418668468780746849 : Int) * 4090360018053147602561475063442485438479478066799305502408305769000653782619989332345929518272736523896693058526326650390625 = (82183079744259756029704058966335135197070223850008342844310800680508557704417076671413935192418668468780746849 : Int) * 4090360018053147602561475063442485438479478066799305502408305769000653782619989332345929518272736523896693058526326650390625 := rfl
  have hBridge19 : (q11EdgeS001G006082F03LogP4 * (q11EdgeS001G006082F03LogY ^ 2)) = q11EdgeS001G006082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082F03LogY ^ 2) 4 q11EdgeS001G006082F03LogP4 q11EdgeS001G006082F03LogP5 q11EdgeS001G006082F03LogP4_exact hBridge19
theorem q11EdgeS001G006082F03LogP6_exact : (q11EdgeS001G006082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G006082F03LogP6 := by
  have hBridge1 : q11EdgeS001G006082F03LogP6 = N3.frac (790203400897590816236257887880290913365667183567173360128862580289006256208359863591949759361697858702595454201268560079602361436481) (21583100926773605958120940569976578897867883561739922483795522147840541729671883947057506380745756770370107402771737024439705679194070882246337890625) := rfl
  have hBridge2 : q11EdgeS001G006082F03LogP5 = N3.frac (82183079744259756029704058966335135197070223850008342844310800680508557704417076671413935192418668468780746849) (4090360018053147602561475063442485438479478066799305502408305769000653782619989332345929518272736523896693058526326650390625) := rfl
  have hBridge3 : q11EdgeS001G006082F03LogY = N3.frac (98056918513) (2297080174065) := rfl
  have hInt4 : (2297080174065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2297080174065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5276577326082490698624225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (98056918513 : Int) * (98056918513 : Int) * (5276577326082490698624225 : Int) = (9615159268265122131169 : Int) * 2297080174065 * 2297080174065 := rfl
  have hBridge8 : (q11EdgeS001G006082F03LogY * q11EdgeS001G006082F03LogY) = N3.frac (9615159268265122131169) (5276577326082490698624225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082F03LogY ^ 2) = (q11EdgeS001G006082F03LogY * q11EdgeS001G006082F03LogY) := pow_two q11EdgeS001G006082F03LogY
  have hBridge10 : (q11EdgeS001G006082F03LogY ^ 2) = N3.frac (9615159268265122131169) (5276577326082490698624225) := hBridge9.trans hBridge8
  have hInt11 : (4090360018053147602561475063442485438479478066799305502408305769000653782619989332345929518272736523896693058526326650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5276577326082490698624225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21583100926773605958120940569976578897867883561739922483795522147840541729671883947057506380745756770370107402771737024439705679194070882246337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (82183079744259756029704058966335135197070223850008342844310800680508557704417076671413935192418668468780746849 : Int) * (9615159268265122131169 : Int) * (21583100926773605958120940569976578897867883561739922483795522147840541729671883947057506380745756770370107402771737024439705679194070882246337890625 : Int) = (790203400897590816236257887880290913365667183567173360128862580289006256208359863591949759361697858702595454201268560079602361436481 : Int) * 4090360018053147602561475063442485438479478066799305502408305769000653782619989332345929518272736523896693058526326650390625 * 5276577326082490698624225 := rfl
  have hBridge15 : (q11EdgeS001G006082F03LogP5 * (q11EdgeS001G006082F03LogY ^ 2)) = N3.frac (790203400897590816236257887880290913365667183567173360128862580289006256208359863591949759361697858702595454201268560079602361436481) (21583100926773605958120940569976578897867883561739922483795522147840541729671883947057506380745756770370107402771737024439705679194070882246337890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21583100926773605958120940569976578897867883561739922483795522147840541729671883947057506380745756770370107402771737024439705679194070882246337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21583100926773605958120940569976578897867883561739922483795522147840541729671883947057506380745756770370107402771737024439705679194070882246337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (790203400897590816236257887880290913365667183567173360128862580289006256208359863591949759361697858702595454201268560079602361436481 : Int) * 21583100926773605958120940569976578897867883561739922483795522147840541729671883947057506380745756770370107402771737024439705679194070882246337890625 = (790203400897590816236257887880290913365667183567173360128862580289006256208359863591949759361697858702595454201268560079602361436481 : Int) * 21583100926773605958120940569976578897867883561739922483795522147840541729671883947057506380745756770370107402771737024439705679194070882246337890625 := rfl
  have hBridge19 : (q11EdgeS001G006082F03LogP5 * (q11EdgeS001G006082F03LogY ^ 2)) = q11EdgeS001G006082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082F03LogY ^ 2) 5 q11EdgeS001G006082F03LogP5 q11EdgeS001G006082F03LogP6 q11EdgeS001G006082F03LogP5_exact hBridge19
def q11EdgeS001G006082F03LogPositive : QI := ⟨((976136276339 : Rat) / 274877906944), ((1952272552679 : Rat) / 549755813888)⟩
theorem q11EdgeS001G006082F03LogPositive_exact : logPos q11EdgeS001G006082F03LogArgument q11EdgeS001G006082F03LogK = q11EdgeS001G006082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G006082F03LogArgument q11EdgeS001G006082F03LogK q11EdgeS001G006082F03LogDown q11EdgeS001G006082F03LogUp q11EdgeS001G006082F03LogY q11EdgeS001G006082F03LogH0 q11EdgeS001G006082F03LogP6 q11EdgeS001G006082F03LogPositive
    q11EdgeS001G006082F03LogDown_exact q11EdgeS001G006082F03LogUp_exact q11EdgeS001G006082F03LogY_exact q11EdgeS001G006082F03LogH0_exact q11EdgeS001G006082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G006082F03LogDown = N3.frac (1197568546289) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G006082F03LogUp = N3.frac (598784273145) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G006082F03LogY = N3.frac (98056918513) (2297080174065) := rfl
  have hBridge7 : q11EdgeS001G006082F03LogH0 = N3.frac (105049746577046800562742250329328255480628582436448650823450575128389898458869734244363914970294384293909158536541299022955956) (104985907130030788465744526628357126254306603714515507895146514737683447087246392863545524302333570780015121835509050693359375) := rfl
  have hBridge8 : q11EdgeS001G006082F03LogP6 = N3.frac (790203400897590816236257887880290913365667183567173360128862580289006256208359863591949759361697858702595454201268560079602361436481) (21583100926773605958120940569976578897867883561739922483795522147840541729671883947057506380745756770370107402771737024439705679194070882246337890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1197568546289 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1197568546288 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G006082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2297080174065 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2297080174064 rfl
  have hInt15 : (0 : Int) * 2297080174065 ≤ (98056918513 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 98056918513 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G006082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2297080174065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (104985907130030788465744526628357126254306603714515507895146514737683447087246392863545524302333570780015121835509050693359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (241161045824623048157701631517287615141225794716418258442925037842315980450041161360536526757456086453050133889243312464584862064599609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (98056918513 : Int) * (105049746577046800562742250329328255480628582436448650823450575128389898458869734244363914970294384293909158536541299022955956 : Int) * (241161045824623048157701631517287615141225794716418258442925037842315980450041161360536526757456086453050133889243312464584862064599609375 : Int) = (10300854439916778798968179384365188161692442557989548354903883394847512786073733812881558039759817256329357400842028491153158693880013428 : Int) * 2297080174065 * 104985907130030788465744526628357126254306603714515507895146514737683447087246392863545524302333570780015121835509050693359375 := rfl
  have hBridge21 : (q11EdgeS001G006082F03LogY * q11EdgeS001G006082F03LogH0) = N3.frac (10300854439916778798968179384365188161692442557989548354903883394847512786073733812881558039759817256329357400842028491153158693880013428) (241161045824623048157701631517287615141225794716418258442925037842315980450041161360536526757456086453050133889243312464584862064599609375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (241161045824623048157701631517287615141225794716418258442925037842315980450041161360536526757456086453050133889243312464584862064599609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (241161045824623048157701631517287615141225794716418258442925037842315980450041161360536526757456086453050133889243312464584862064599609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (10300854439916778798968179384365188161692442557989548354903883394847512786073733812881558039759817256329357400842028491153158693880013428 : Int) * (241161045824623048157701631517287615141225794716418258442925037842315980450041161360536526757456086453050133889243312464584862064599609375 : Int) = (20601708879833557597936358768730376323384885115979096709807766789695025572147467625763116079519634512658714801684056982306317387760026856 : Int) * 1 * 241161045824623048157701631517287615141225794716418258442925037842315980450041161360536526757456086453050133889243312464584862064599609375 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G006082F03LogY * q11EdgeS001G006082F03LogH0)) = N3.frac (20601708879833557597936358768730376323384885115979096709807766789695025572147467625763116079519634512658714801684056982306317387760026856) (241161045824623048157701631517287615141225794716418258442925037842315980450041161360536526757456086453050133889243312464584862064599609375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2297080174065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (21583100926773605958120940569976578897867883561739922483795522147840541729671883947057506380745756770370107402771737024439705679194070882246337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (49578113233735577593128171264803320167687563829374693313336625157229114260258587352443336001648311126591918547231646747562364280660485391106365960005679931640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (98056918513 : Int) * (790203400897590816236257887880290913365667183567173360128862580289006256208359863591949759361697858702595454201268560079602361436481 : Int) * (49578113233735577593128171264803320167687563829374693313336625157229114260258587352443336001648311126591918547231646747562364280660485391106365960005679931640625 : Int) = (77484910490510533725695897067931176390631569590924530835900281214774006454770343493615613036519965824126990354218014696954413548819391042472753 : Int) * 2297080174065 * 21583100926773605958120940569976578897867883561739922483795522147840541729671883947057506380745756770370107402771737024439705679194070882246337890625 := rfl
  have hBridge31 : (q11EdgeS001G006082F03LogY * q11EdgeS001G006082F03LogP6) = N3.frac (77484910490510533725695897067931176390631569590924530835900281214774006454770343493615613036519965824126990354218014696954413548819391042472753) (49578113233735577593128171264803320167687563829374693313336625157229114260258587352443336001648311126591918547231646747562364280660485391106365960005679931640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2297080174065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2297080174065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5276577326082490698624225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (98056918513 : Int) * (98056918513 : Int) * (5276577326082490698624225 : Int) = (9615159268265122131169 : Int) * 2297080174065 * 2297080174065 := rfl
  have hBridge36 : (q11EdgeS001G006082F03LogY * q11EdgeS001G006082F03LogY) = N3.frac (9615159268265122131169) (5276577326082490698624225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G006082F03LogY ^ 2) = (q11EdgeS001G006082F03LogY * q11EdgeS001G006082F03LogY) := pow_two q11EdgeS001G006082F03LogY
  have hBridge38 : (q11EdgeS001G006082F03LogY ^ 2) = N3.frac (9615159268265122131169) (5276577326082490698624225) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5276577326082490698624225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5276577326082490698624225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5276577326082490698624225 - (9615159268265122131169 : Int) * 1) * (5276577326082490698624225 : Int) = (5266962166814225576493056 : Int) * 1 * 5276577326082490698624225 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G006082F03LogY ^ 2)) = N3.frac (5266962166814225576493056) (5276577326082490698624225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (49578113233735577593128171264803320167687563829374693313336625157229114260258587352443336001648311126591918547231646747562364280660485391106365960005679931640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5276577326082490698624225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (49487770303934078860614252923268028647270857363379596987166307140268923340690084045829899627863707445917531786483523565111403629912758315680704915046400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5266962166814225576493056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (77484910490510533725695897067931176390631569590924530835900281214774006454770343493615613036519965824126990354218014696954413548819391042472753 : Int) * 5276577326082490698624225 * (49487770303934078860614252923268028647270857363379596987166307140268923340690084045829899627863707445917531786483523565111403629912758315680704915046400000000000 : Int) = (77484910490510533725695897067931176390631569590924530835900281214774006454770343493615613036519965824126990354218014696954413548819391042472753 : Int) * 49578113233735577593128171264803320167687563829374693313336625157229114260258587352443336001648311126591918547231646747562364280660485391106365960005679931640625 * (5266962166814225576493056 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G006082F03LogY * q11EdgeS001G006082F03LogP6) / ((1 : Rat) - (q11EdgeS001G006082F03LogY ^ 2))) = N3.frac (77484910490510533725695897067931176390631569590924530835900281214774006454770343493615613036519965824126990354218014696954413548819391042472753) (49487770303934078860614252923268028647270857363379596987166307140268923340690084045829899627863707445917531786483523565111403629912758315680704915046400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (49487770303934078860614252923268028647270857363379596987166307140268923340690084045829899627863707445917531786483523565111403629912758315680704915046400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (24743885151967039430307126461634014323635428681689798493583153570134461670345042022914949813931853722958765893241761782555701814956379157840352457523200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (77484910490510533725695897067931176390631569590924530835900281214774006454770343493615613036519965824126990354218014696954413548819391042472753 : Int) * (24743885151967039430307126461634014323635428681689798493583153570134461670345042022914949813931853722958765893241761782555701814956379157840352457523200000000000 : Int) = (77484910490510533725695897067931176390631569590924530835900281214774006454770343493615613036519965824126990354218014696954413548819391042472753 : Int) * 1 * 49487770303934078860614252923268028647270857363379596987166307140268923340690084045829899627863707445917531786483523565111403629912758315680704915046400000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G006082F03LogY * q11EdgeS001G006082F03LogP6) / ((1 : Rat) - (q11EdgeS001G006082F03LogY ^ 2)))) = N3.frac (77484910490510533725695897067931176390631569590924530835900281214774006454770343493615613036519965824126990354218014696954413548819391042472753) (24743885151967039430307126461634014323635428681689798493583153570134461670345042022914949813931853722958765893241761782555701814956379157840352457523200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS001G006082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS001G006082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G006082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G006082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((598784273145 : Int) * 1099511627776 - (1197568546289 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS001G006082F03LogUp - q11EdgeS001G006082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1197568546289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1197568546289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1197568546289 : Int) = (1 : Int) * 1099511627776 * (1197568546289 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G006082F03LogUp - q11EdgeS001G006082F03LogDown) / q11EdgeS001G006082F03LogDown) = N3.frac (1) (1197568546289) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (241161045824623048157701631517287615141225794716418258442925037842315980450041161360536526757456086453050133889243312464584862064599609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (24743885151967039430307126461634014323635428681689798493583153570134461670345042022914949813931853722958765893241761782555701814956379157840352457523200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1905279156701462036133648737545819102919928008490114484005902824900353548616568235764451135672752736667824973779615657256789039751641195153707139229286400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((20601708879833557597936358768730376323384885115979096709807766789695025572147467625763116079519634512658714801684056982306317387760026856 : Int) * 24743885151967039430307126461634014323635428681689798493583153570134461670345042022914949813931853722958765893241761782555701814956379157840352457523200000000000 - (77484910490510533725695897067931176390631569590924530835900281214774006454770343493615613036519965824126990354218014696954413548819391042472753 : Int) * 241161045824623048157701631517287615141225794716418258442925037842315980450041161360536526757456086453050133889243312464584862064599609375) * (1905279156701462036133648737545819102919928008490114484005902824900353548616568235764451135672752736667824973779615657256789039751641195153707139229286400000000000 : Int) = (162762631862706033836067738285892941103961858351996971720120171827594278092479291483422329755871395780714737348067794756656573908934363965487672148719105015865923 : Int) * 241161045824623048157701631517287615141225794716418258442925037842315980450041161360536526757456086453050133889243312464584862064599609375 * 24743885151967039430307126461634014323635428681689798493583153570134461670345042022914949813931853722958765893241761782555701814956379157840352457523200000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G006082F03LogY * q11EdgeS001G006082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G006082F03LogY * q11EdgeS001G006082F03LogP6) / ((1 : Rat) - (q11EdgeS001G006082F03LogY ^ 2))))) = N3.frac (162762631862706033836067738285892941103961858351996971720120171827594278092479291483422329755871395780714737348067794756656573908934363965487672148719105015865923) (1905279156701462036133648737545819102919928008490114484005902824900353548616568235764451135672752736667824973779615657256789039751641195153707139229286400000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G006082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1905279156701462036133648737545819102919928008490114484005902824900353548616568235764451135672752736667824973779615657256789039751641195153707139229286400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3721248352932543039323532690519177935390484391582254851574028954883503024641734835477443624360845188804345651913311830579666093264924209284584256307200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((162762631862706033836067738285892941103961858351996971720120171827594278092479291483422329755871395780714737348067794756656573908934363965487672148719105015865923 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 1905279156701462036133648737545819102919928008490114484005902824900353548616568235764451135672752736667824973779615657256789039751641195153707139229286400000000000) * (3721248352932543039323532690519177935390484391582254851574028954883503024641734835477443624360845188804345651913311830579666093264924209284584256307200000000000000000000 : Int) = (13214759785349510214016320919108964813575735735913542614250316782535852087776619845382687187093355840900244163751238962442851315532572537825647913928684448494822819883887 : Int) * 1905279156701462036133648737545819102919928008490114484005902824900353548616568235764451135672752736667824973779615657256789039751641195153707139229286400000000000 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G006082F03LogY * q11EdgeS001G006082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G006082F03LogY * q11EdgeS001G006082F03LogP6) / ((1 : Rat) - (q11EdgeS001G006082F03LogY ^ 2))))) + ((q11EdgeS001G006082F03LogK : Rat) * L2.lo)) = N3.frac (13214759785349510214016320919108964813575735735913542614250316782535852087776619845382687187093355840900244163751238962442851315532572537825647913928684448494822819883887) (3721248352932543039323532690519177935390484391582254851574028954883503024641734835477443624360845188804345651913311830579666093264924209284584256307200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (241161045824623048157701631517287615141225794716418258442925037842315980450041161360536526757456086453050133889243312464584862064599609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (24743885151967039430307126461634014323635428681689798493583153570134461670345042022914949813931853722958765893241761782555701814956379157840352457523200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (381055831340292407226729747509163820583985601698022896801180564980070709723313647152890227134550547333564994755923131451357807950328239030741427845857280000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((20601708879833557597936358768730376323384885115979096709807766789695025572147467625763116079519634512658714801684056982306317387760026856 : Int) * 24743885151967039430307126461634014323635428681689798493583153570134461670345042022914949813931853722958765893241761782555701814956379157840352457523200000000000 + (77484910490510533725695897067931176390631569590924530835900281214774006454770343493615613036519965824126990354218014696954413548819391042472753 : Int) * 241161045824623048157701631517287615141225794716418258442925037842315980450041161360536526757456086453050133889243312464584862064599609375) * (381055831340292407226729747509163820583985601698022896801180564980070709723313647152890227134550547333564994755923131451357807950328239030741427845857280000000000 : Int) = (32552526372541209153748790764903026972226001362679627175476377765994405364224519711723864758100858759503828994428506334442617691701725459293471733381065111333977 : Int) * 241161045824623048157701631517287615141225794716418258442925037842315980450041161360536526757456086453050133889243312464584862064599609375 * 24743885151967039430307126461634014323635428681689798493583153570134461670345042022914949813931853722958765893241761782555701814956379157840352457523200000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G006082F03LogY * q11EdgeS001G006082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G006082F03LogY * q11EdgeS001G006082F03LogP6) / ((1 : Rat) - (q11EdgeS001G006082F03LogY ^ 2))))) = N3.frac (32552526372541209153748790764903026972226001362679627175476377765994405364224519711723864758100858759503828994428506334442617691701725459293471733381065111333977) (381055831340292407226729747509163820583985601698022896801180564980070709723313647152890227134550547333564994755923131451357807950328239030741427845857280000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (381055831340292407226729747509163820583985601698022896801180564980070709723313647152890227134550547333564994755923131451357807950328239030741427845857280000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1197568546289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (381055831340292407226729747509163820583985601698022896801180564980070709723313647152890227134550547333564994755923131451357807950328239030741427845857280000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((32552526372541209153748790764903026972226001362679627175476377765994405364224519711723864758100858759503828994428506334442617691701725459293471733381065111333977 : Int) * 1197568546289 + (1 : Int) * 381055831340292407226729747509163820583985601698022896801180564980070709723313647152890227134550547333564994755923131451357807950328239030741427845857280000000000) * (381055831340292407226729747509163820583985601698022896801180564980070709723313647152890227134550547333564994755923131451357807950328239030741427845857280000000000 : Int) = (32552526372859400402609743343984804602810605983169580212683507677578038440483021202697899338549328749116384099341504416337853679123554929742355351664585111333977 : Int) * 381055831340292407226729747509163820583985601698022896801180564980070709723313647152890227134550547333564994755923131451357807950328239030741427845857280000000000 * 1197568546289 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G006082F03LogY * q11EdgeS001G006082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G006082F03LogY * q11EdgeS001G006082F03LogP6) / ((1 : Rat) - (q11EdgeS001G006082F03LogY ^ 2))))) + ((q11EdgeS001G006082F03LogUp - q11EdgeS001G006082F03LogDown) / q11EdgeS001G006082F03LogDown)) = N3.frac (32552526372859400402609743343984804602810605983169580212683507677578038440483021202697899338549328749116384099341504416337853679123554929742355351664585111333977) (381055831340292407226729747509163820583985601698022896801180564980070709723313647152890227134550547333564994755923131451357807950328239030741427845857280000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G006082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (381055831340292407226729747509163820583985601698022896801180564980070709723313647152890227134550547333564994755923131451357807950328239030741427845857280000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (3721248352932543039323532690519177935390484391582254851574028954883503024641734835477443624360845188804345651913311830579666093264924209284584256307200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((32552526372859400402609743343984804602810605983169580212683507677578038440483021202697899338549328749116384099341504416337853679123554929742355351664585111333977 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 381055831340292407226729747509163820583985601698022896801180564980070709723313647152890227134550547333564994755923131451357807950328239030741427845857280000000000) * (3721248352932543039323532690519177935390484391582254851574028954883503024641734835477443624360845188804345651913311830579666093264924209284584256307200000000000000000000 : Int) = (13214759785352617573755593134377594485628000218826784850300896873556841319280458377911142137640148983759012598960230155818577525211442633469218323710641531535003479446673 : Int) * 381055831340292407226729747509163820583985601698022896801180564980070709723313647152890227134550547333564994755923131451357807950328239030741427845857280000000000 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G006082F03LogY * q11EdgeS001G006082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G006082F03LogY * q11EdgeS001G006082F03LogP6) / ((1 : Rat) - (q11EdgeS001G006082F03LogY ^ 2))))) + ((q11EdgeS001G006082F03LogUp - q11EdgeS001G006082F03LogDown) / q11EdgeS001G006082F03LogDown)) + ((q11EdgeS001G006082F03LogK : Rat) * L2.hi)) = N3.frac (13214759785352617573755593134377594485628000218826784850300896873556841319280458377911142137640148983759012598960230155818577525211442633469218323710641531535003479446673) (3721248352932543039323532690519177935390484391582254851574028954883503024641734835477443624360845188804345651913311830579666093264924209284584256307200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (3721248352932543039323532690519177935390484391582254851574028954883503024641734835477443624360845188804345651913311830579666093264924209284584256307200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3904545105356 : Int) * 3721248352932543039323532690519177935390484391582254851574028954883503024641734835477443624360845188804345651913311830579666093264924209284584256307200000000000000000000 ≤ (13214759785349510214016320919108964813575735735913542614250316782535852087776619845382687187093355840900244163751238962442851315532572537825647913928684448494822819883887 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1626599460915744326984571611216142320703673217949231410643850054332111527973383888467572821355232601466001422729210637567404653041441095931449641436271799243054684045312 rfl
  have hInt114 : (13214759785349510214016320919108964813575735735913542614250316782535852087776619845382687187093355840900244163751238962442851315532572537825647913928684448494822819883887 : Int) * 1099511627776 < ((3904545105356 : Int)+1) * 3721248352932543039323532690519177935390484391582254851574028954883503024641734835477443624360845188804345651913311830579666093264924209284584256307200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2094648892016798712338961079303035614686811173633023440930178900551391496668350947009870803005612587338344229184101193012261440223483113353134614870928200756945315954687 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G006082F03LogY * q11EdgeS001G006082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G006082F03LogY * q11EdgeS001G006082F03LogP6) / ((1 : Rat) - (q11EdgeS001G006082F03LogY ^ 2))))) + ((q11EdgeS001G006082F03LogK : Rat) * L2.lo))) = N3.frac (3904545105356) 1099511627776 := root129_rdn_cert (3904545105356 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (3721248352932543039323532690519177935390484391582254851574028954883503024641734835477443624360845188804345651913311830579666093264924209284584256307200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3904545105358 : Int)-1) * 3721248352932543039323532690519177935390484391582254851574028954883503024641734835477443624360845188804345651913311830579666093264924209284584256307200000000000000000000 < (13214759785352617573755593134377594485628000218826784850300896873556841319280458377911142137640148983759012598960230155818577525211442633469218323710641531535003479446673 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1321929272996001651241530747815340540123098372134321906615932812001413795964276766980238958393779683947953550209411977108883653287424454473850993610911608235190017589247 rfl
  have hInt118 : (13214759785352617573755593134377594485628000218826784850300896873556841319280458377911142137640148983759012598960230155818577525211442633469218323710641531535003479446673 : Int) * 1099511627776 ≤ (3904545105358 : Int) * 3721248352932543039323532690519177935390484391582254851574028954883503024641734835477443624360845188804345651913311830579666093264924209284584256307200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2399319079936541388082001942703837395267386019447932944958096142882089228677458068497204665967065504856392101703899853470782439977499754810733262696288391764809982410752 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G006082F03LogY * q11EdgeS001G006082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G006082F03LogY * q11EdgeS001G006082F03LogP6) / ((1 : Rat) - (q11EdgeS001G006082F03LogY ^ 2))))) + ((q11EdgeS001G006082F03LogUp - q11EdgeS001G006082F03LogDown) / q11EdgeS001G006082F03LogDown)) + ((q11EdgeS001G006082F03LogK : Rat) * L2.hi))) = N3.frac (3904545105358) 1099511627776 := root129_rup_cert (3904545105358 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G006082F03LogPositive.lo = N3.frac (976136276339) (274877906944) := rfl
  have hBridge121 : q11EdgeS001G006082F03LogPositive.hi = N3.frac (1952272552679) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3904545105356 : Int) * 274877906944 = (976136276339 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G006082F03LogY * q11EdgeS001G006082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G006082F03LogY * q11EdgeS001G006082F03LogP6) / ((1 : Rat) - (q11EdgeS001G006082F03LogY ^ 2))))) + ((q11EdgeS001G006082F03LogK : Rat) * L2.lo))) = q11EdgeS001G006082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3904545105358 : Int) * 549755813888 = (1952272552679 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G006082F03LogY * q11EdgeS001G006082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G006082F03LogY * q11EdgeS001G006082F03LogP6) / ((1 : Rat) - (q11EdgeS001G006082F03LogY ^ 2))))) + ((q11EdgeS001G006082F03LogUp - q11EdgeS001G006082F03LogDown) / q11EdgeS001G006082F03LogDown)) + ((q11EdgeS001G006082F03LogK : Rat) * L2.hi))) = q11EdgeS001G006082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G006082F03LogValue : QI := ⟨((976136276339 : Rat) / 274877906944), ((1952272552679 : Rat) / 549755813888)⟩
theorem q11EdgeS001G006082F03LogValue_exact : logI q11EdgeS001G006082F03LogArgument = q11EdgeS001G006082F03LogValue := by
  refine q11LogI082_exact q11EdgeS001G006082F03LogArgument q11EdgeS001G006082F03LogK q11EdgeS001G006082F03LogPositive q11EdgeS001G006082F03LogValue q11EdgeS001G006082F03LogK_exact q11EdgeS001G006082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G006082F03LogArgument = N3.frac (873565788400864351134704832518206089267162121) (25063694290973776644765473509653828025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25063694290973776644765473509653828025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25063694290973776644765473509653828024999999 rfl
  have hInt7 : (0 : Int) * 25063694290973776644765473509653828025000000 < (873565788400864351134704832518206089267162121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 873565788400864351134704832518206089267162120 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G006082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G006082F03LogPositive.lo = N3.frac (976136276339) (274877906944) := rfl
  have hBridge10 : q11EdgeS001G006082F03LogPositive.hi = N3.frac (1952272552679) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G006082F03LogValue.lo = N3.frac (976136276339) (274877906944) := rfl
  have hBridge12 : q11EdgeS001G006082F03LogValue.hi = N3.frac (1952272552679) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (976136276339 : Int) * 274877906944 = (976136276339 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS001G006082F03LogPositive.lo = q11EdgeS001G006082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1952272552679 : Int) * 549755813888 = (1952272552679 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G006082F03LogPositive.hi = q11EdgeS001G006082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G006082F03AtanMagnitude : Rat := ((29553322740861342027261 : Rat) / 408538095350000000000)
def q11EdgeS001G006082F03AtanReduced : Rat := ((408538095350000000000 : Rat) / 29553322740861342027261)
def q11EdgeS001G006082F03AtanRatio : Rat := ((408538095350000000000 : Rat) / 29553322740861342027261)
def q11EdgeS001G006082F03AtanDown : Rat := ((7599693445 : Rat) / 549755813888)
def q11EdgeS001G006082F03AtanUp : Rat := ((15199386891 : Rat) / 1099511627776)
def q11EdgeS001G006082F03AtanIndex : Nat := 0
theorem q11EdgeS001G006082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G006082F03AtanArgument = q11EdgeS001G006082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS001G006082F03AtanArgument = N3.frac (29553322740861342027261) (408538095350000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (408538095350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 408538095349999999999 rfl
  have hInt5 : (0 : Int) * 408538095350000000000 ≤ (29553322740861342027261 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29553322740861342027261 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G006082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G006082F03AtanMagnitude = N3.frac (29553322740861342027261) (408538095350000000000) := rfl
  have hInt8 : (408538095350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (408538095350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (29553322740861342027261 : Int) * 408538095350000000000 = (29553322740861342027261 : Int) * 408538095350000000000 := rfl
  have hBridge11 : q11EdgeS001G006082F03AtanArgument = q11EdgeS001G006082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G006082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS001G006082F03AtanMagnitude = q11EdgeS001G006082F03AtanReduced := by
  have hBridge1 : q11EdgeS001G006082F03AtanMagnitude = N3.frac (29553322740861342027261) (408538095350000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (408538095350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 408538095349999999999 rfl
  have hInt5 : (1 : Int) * 408538095350000000000 < (29553322740861342027261 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29144784645511342027260 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G006082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (408538095350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (29553322740861342027261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (29553322740861342027261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 408538095350000000000 * (29553322740861342027261 : Int) = (408538095350000000000 : Int) * 1 * (29553322740861342027261 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G006082F03AtanMagnitude) = N3.frac (408538095350000000000) (29553322740861342027261) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G006082F03AtanReduced = N3.frac (408538095350000000000) (29553322740861342027261) := rfl
  have hInt14 : (29553322740861342027261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (29553322740861342027261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (408538095350000000000 : Int) * 29553322740861342027261 = (408538095350000000000 : Int) * 29553322740861342027261 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G006082F03AtanMagnitude) = q11EdgeS001G006082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G006082F03AtanIndex_exact : atIdx q11EdgeS001G006082F03AtanReduced = q11EdgeS001G006082F03AtanIndex := by
  have hBridge1 : q11EdgeS001G006082F03AtanReduced = N3.frac (408538095350000000000) (29553322740861342027261) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (29553322740861342027261 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29553322740861342027260 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (408538095350000000000 : Int) * 8 < (1 : Int) * 29553322740861342027261 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26285017978061342027260 rfl
  have hBridge13 : q11EdgeS001G006082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G006082F03AtanIndex]
theorem q11EdgeS001G006082F03AtanRatio_exact : (q11EdgeS001G006082F03AtanReduced - (q11EdgeS001G006082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS001G006082F03AtanReduced * ((q11EdgeS001G006082F03AtanIndex : Rat) / 4)) = q11EdgeS001G006082F03AtanRatio := by
  have hBridge1 : q11EdgeS001G006082F03AtanReduced = N3.frac (408538095350000000000) (29553322740861342027261) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G006082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G006082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G006082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G006082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (29553322740861342027261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29553322740861342027261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((408538095350000000000 : Int) * 1 - (0 : Int) * 29553322740861342027261) * (29553322740861342027261 : Int) = (408538095350000000000 : Int) * 29553322740861342027261 * 1 := rfl
  have hBridge16 : (q11EdgeS001G006082F03AtanReduced - ((q11EdgeS001G006082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (408538095350000000000) (29553322740861342027261) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (29553322740861342027261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (408538095350000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 29553322740861342027261 * 1 := rfl
  have hBridge22 : (q11EdgeS001G006082F03AtanReduced * ((q11EdgeS001G006082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G006082F03AtanReduced * ((q11EdgeS001G006082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (29553322740861342027261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29553322740861342027261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (408538095350000000000 : Int) * 1 * (29553322740861342027261 : Int) = (408538095350000000000 : Int) * 29553322740861342027261 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G006082F03AtanReduced - ((q11EdgeS001G006082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G006082F03AtanReduced * ((q11EdgeS001G006082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (408538095350000000000) (29553322740861342027261) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G006082F03AtanRatio = N3.frac (408538095350000000000) (29553322740861342027261) := rfl
  have hInt35 : (29553322740861342027261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (29553322740861342027261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (408538095350000000000 : Int) * 29553322740861342027261 = (408538095350000000000 : Int) * 29553322740861342027261 := rfl
  have hBridge38 : ((q11EdgeS001G006082F03AtanReduced - ((q11EdgeS001G006082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G006082F03AtanReduced * ((q11EdgeS001G006082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G006082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G006082F03AtanDown_exact : rdn q11EdgeS001G006082F03AtanRatio = q11EdgeS001G006082F03AtanDown := by
  have hBridge1 : q11EdgeS001G006082F03AtanRatio = N3.frac (408538095350000000000) (29553322740861342027261) := rfl
  have hInt2 : 0 < (29553322740861342027261 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (15199386890 : Int) * 29553322740861342027261 ≤ (408538095350000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3398447124643133991710 rfl
  have hInt4 : (408538095350000000000 : Int) * 1099511627776 < ((15199386890 : Int)+1) * 29553322740861342027261 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26154875616218208035550 rfl
  have hBridge5 : (rdn q11EdgeS001G006082F03AtanRatio) = N3.frac (15199386890) 1099511627776 := root129_rdn_cert (15199386890 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G006082F03AtanDown = N3.frac (7599693445) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (15199386890 : Int) * 549755813888 = (7599693445 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G006082F03AtanRatio) = q11EdgeS001G006082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G006082F03AtanUp_exact : rup q11EdgeS001G006082F03AtanRatio = q11EdgeS001G006082F03AtanUp := by
  have hBridge1 : q11EdgeS001G006082F03AtanRatio = N3.frac (408538095350000000000) (29553322740861342027261) := rfl
  have hInt2 : 0 < (29553322740861342027261 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((15199386891 : Int)-1) * 29553322740861342027261 < (408538095350000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3398447124643133991709 rfl
  have hInt4 : (408538095350000000000 : Int) * 1099511627776 ≤ (15199386891 : Int) * 29553322740861342027261 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26154875616218208035551 rfl
  have hBridge5 : (rup q11EdgeS001G006082F03AtanRatio) = N3.frac (15199386891) 1099511627776 := root129_rup_cert (15199386891 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G006082F03AtanUp = N3.frac (15199386891) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (15199386891 : Int) * 1099511627776 = (15199386891 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G006082F03AtanRatio) = q11EdgeS001G006082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G006082F03AtanH0 : Rat := ((1747446474255605524440380901741314100423659946022881546699658320978189419772556847817042837168170936621703487902973270457 : Rat) / (693 * 2 ^ 390))
def q11EdgeS001G006082F03AtanH1 : Rat := ((1927173591218030949671344974253719033583464740060212063886343153233988194126648165626355162717791 : Rat) / (693 * 2 ^ 312))
def q11EdgeS001G006082F03AtanH2 : Rat := ((19129029841710766308411765758877923913623017076868948344658700260541158637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS001G006082F03AtanH3 : Rat := ((9041697519128480545061139607634083180455882917839 : Rat) / (693 * 2 ^ 156))
def q11EdgeS001G006082F03AtanH4 : Rat := ((3324026205876108446729759 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G006082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G006082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G006082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G006082F03AtanP1 : Rat := ((57755340457975968025 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G006082F03AtanP2 : Rat := ((3335679351416715699967994288435822400625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G006082F03AtanP3 : Rat := ((192653296599712876921064027105726636691779914513213740015625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G006082F03AtanP4 : Rat := ((11126756735467841112415151792242437175940219627826983956714836424886538000390625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G006082F03AtanP5 : Rat := ((642629623450022409418088697627793309254611055416290243179778865556328374202423121207344312509765625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G006082F03AtanP6 : Rat := ((37115292690736941144626168042842444267125370023825373832673252979641914462303993529320547501643185253325529375244140625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G006082F03AtanH6_exact : hsum (-q11EdgeS001G006082F03AtanDown ^ 2) 6 0 = q11EdgeS001G006082F03AtanH6 := by
  have hBridge1 : q11EdgeS001G006082F03AtanDown = N3.frac (7599693445) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7599693445 : Int) * (7599693445 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (57755340457975968025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G006082F03AtanDown * q11EdgeS001G006082F03AtanDown) = N3.frac (57755340457975968025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082F03AtanDown ^ 2) = (q11EdgeS001G006082F03AtanDown * q11EdgeS001G006082F03AtanDown) := pow_two q11EdgeS001G006082F03AtanDown
  have hBridge8 : (q11EdgeS001G006082F03AtanDown ^ 2) = N3.frac (57755340457975968025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G006082F03AtanDown ^ 2)) = N3.frac (-57755340457975968025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (57755340457975968025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G006082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G006082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G006082F03AtanH5_exact : hsum (-q11EdgeS001G006082F03AtanDown ^ 2) 5 1 = q11EdgeS001G006082F03AtanH5 := by
  have hBridge1 : q11EdgeS001G006082F03AtanDown = N3.frac (7599693445) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7599693445 : Int) * (7599693445 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (57755340457975968025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G006082F03AtanDown * q11EdgeS001G006082F03AtanDown) = N3.frac (57755340457975968025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082F03AtanDown ^ 2) = (q11EdgeS001G006082F03AtanDown * q11EdgeS001G006082F03AtanDown) := pow_two q11EdgeS001G006082F03AtanDown
  have hBridge8 : (q11EdgeS001G006082F03AtanDown ^ 2) = N3.frac (57755340457975968025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G006082F03AtanDown ^ 2)) = N3.frac (-57755340457975968025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (57755340457975968025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G006082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G006082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-57755340457975968025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G006082F03AtanDown ^ 2)) * q11EdgeS001G006082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G006082F03AtanDown ^ 2)) * q11EdgeS001G006082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G006082F03AtanDown ^ 2)) * q11EdgeS001G006082F03AtanH6)) = q11EdgeS001G006082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G006082F03AtanDown ^ 2) 5 0 q11EdgeS001G006082F03AtanH6 q11EdgeS001G006082F03AtanH5 q11EdgeS001G006082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d73361e3b6203b7a : q11EdgeS001G006082F03AtanH4 = N3.frac (3324026205876108446729759) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G006082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082F03AtanH4_exact : hsum (-q11EdgeS001G006082F03AtanDown ^ 2) 4 2 = q11EdgeS001G006082F03AtanH4 := by
  have hBridge1 : q11EdgeS001G006082F03AtanDown = N3.frac (7599693445) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7599693445 : Int) * (7599693445 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (57755340457975968025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G006082F03AtanDown * q11EdgeS001G006082F03AtanDown) = N3.frac (57755340457975968025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082F03AtanDown ^ 2) = (q11EdgeS001G006082F03AtanDown * q11EdgeS001G006082F03AtanDown) := pow_two q11EdgeS001G006082F03AtanDown
  have hBridge8 : (q11EdgeS001G006082F03AtanDown ^ 2) = N3.frac (57755340457975968025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G006082F03AtanDown ^ 2)) = N3.frac (-57755340457975968025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (57755340457975968025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G006082F03AtanH4 = N3.frac (3324026205876108446729759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d73361e3b6203b7a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G006082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-57755340457975968025 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-57755340457975968025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G006082F03AtanDown ^ 2)) * q11EdgeS001G006082F03AtanH5) = N3.frac (-57755340457975968025) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-57755340457975968025 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3324026205876108446729759 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G006082F03AtanDown ^ 2)) * q11EdgeS001G006082F03AtanH5)) = N3.frac (3324026205876108446729759) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3324026205876108446729759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3324026205876108446729759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G006082F03AtanDown ^ 2)) * q11EdgeS001G006082F03AtanH5)) = q11EdgeS001G006082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G006082F03AtanDown ^ 2) 4 1 q11EdgeS001G006082F03AtanH5 q11EdgeS001G006082F03AtanH4 q11EdgeS001G006082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d0f98dfd2c5eaf7f : q11EdgeS001G006082F03AtanH3 = N3.frac (9041697519128480545061139607634083180455882917839) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G006082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082F03AtanH3_exact : hsum (-q11EdgeS001G006082F03AtanDown ^ 2) 3 3 = q11EdgeS001G006082F03AtanH3 := by
  have hBridge1 : q11EdgeS001G006082F03AtanDown = N3.frac (7599693445) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7599693445 : Int) * (7599693445 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (57755340457975968025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G006082F03AtanDown * q11EdgeS001G006082F03AtanDown) = N3.frac (57755340457975968025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082F03AtanDown ^ 2) = (q11EdgeS001G006082F03AtanDown * q11EdgeS001G006082F03AtanDown) := pow_two q11EdgeS001G006082F03AtanDown
  have hBridge8 : (q11EdgeS001G006082F03AtanDown ^ 2) = N3.frac (57755340457975968025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G006082F03AtanDown ^ 2)) = N3.frac (-57755340457975968025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (57755340457975968025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G006082F03AtanH3 = N3.frac (9041697519128480545061139607634083180455882917839) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d0f98dfd2c5eaf7f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G006082F03AtanH4 = N3.frac (3324026205876108446729759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d73361e3b6203b7a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-57755340457975968025 : Int) * (3324026205876108446729759 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-191980265211608760594327828274000523599955975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G006082F03AtanDown ^ 2)) * q11EdgeS001G006082F03AtanH4) = N3.frac (-191980265211608760594327828274000523599955975) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-191980265211608760594327828274000523599955975 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9041697519128480545061139607634083180455882917839 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G006082F03AtanDown ^ 2)) * q11EdgeS001G006082F03AtanH4)) = N3.frac (9041697519128480545061139607634083180455882917839) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9041697519128480545061139607634083180455882917839 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9041697519128480545061139607634083180455882917839 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G006082F03AtanDown ^ 2)) * q11EdgeS001G006082F03AtanH4)) = q11EdgeS001G006082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G006082F03AtanDown ^ 2) 3 2 q11EdgeS001G006082F03AtanH4 q11EdgeS001G006082F03AtanH3 q11EdgeS001G006082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_eb5d8ddff2fcc07b : q11EdgeS001G006082F03AtanH2 = N3.frac (19129029841710766308411765758877923913623017076868948344658700260541158637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G006082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082F03AtanH2_exact : hsum (-q11EdgeS001G006082F03AtanDown ^ 2) 2 4 = q11EdgeS001G006082F03AtanH2 := by
  have hBridge1 : q11EdgeS001G006082F03AtanDown = N3.frac (7599693445) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7599693445 : Int) * (7599693445 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (57755340457975968025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G006082F03AtanDown * q11EdgeS001G006082F03AtanDown) = N3.frac (57755340457975968025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082F03AtanDown ^ 2) = (q11EdgeS001G006082F03AtanDown * q11EdgeS001G006082F03AtanDown) := pow_two q11EdgeS001G006082F03AtanDown
  have hBridge8 : (q11EdgeS001G006082F03AtanDown ^ 2) = N3.frac (57755340457975968025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G006082F03AtanDown ^ 2)) = N3.frac (-57755340457975968025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (57755340457975968025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G006082F03AtanH2 = N3.frac (19129029841710766308411765758877923913623017076868948344658700260541158637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_eb5d8ddff2fcc07b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G006082F03AtanH3 = N3.frac (9041697519128480545061139607634083180455882917839) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d0f98dfd2c5eaf7f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-57755340457975968025 : Int) * (9041697519128480545061139607634083180455882917839 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-522206318535302071475498270798128114291398797472637250363377566097975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G006082F03AtanDown ^ 2)) * q11EdgeS001G006082F03AtanH3) = N3.frac (-522206318535302071475498270798128114291398797472637250363377566097975) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-522206318535302071475498270798128114291398797472637250363377566097975 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19129029841710766308411765758877923913623017076868948344658700260541158637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G006082F03AtanDown ^ 2)) * q11EdgeS001G006082F03AtanH3)) = N3.frac (19129029841710766308411765758877923913623017076868948344658700260541158637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19129029841710766308411765758877923913623017076868948344658700260541158637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19129029841710766308411765758877923913623017076868948344658700260541158637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G006082F03AtanDown ^ 2)) * q11EdgeS001G006082F03AtanH3)) = q11EdgeS001G006082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G006082F03AtanDown ^ 2) 2 3 q11EdgeS001G006082F03AtanH3 q11EdgeS001G006082F03AtanH2 q11EdgeS001G006082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c96fd9fbbd730973 : q11EdgeS001G006082F03AtanH1 = N3.frac (1927173591218030949671344974253719033583464740060212063886343153233988194126648165626355162717791) (((693 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G006082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082F03AtanH1_exact : hsum (-q11EdgeS001G006082F03AtanDown ^ 2) 1 5 = q11EdgeS001G006082F03AtanH1 := by
  have hBridge1 : q11EdgeS001G006082F03AtanDown = N3.frac (7599693445) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7599693445 : Int) * (7599693445 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (57755340457975968025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G006082F03AtanDown * q11EdgeS001G006082F03AtanDown) = N3.frac (57755340457975968025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082F03AtanDown ^ 2) = (q11EdgeS001G006082F03AtanDown * q11EdgeS001G006082F03AtanDown) := pow_two q11EdgeS001G006082F03AtanDown
  have hBridge8 : (q11EdgeS001G006082F03AtanDown ^ 2) = N3.frac (57755340457975968025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G006082F03AtanDown ^ 2)) = N3.frac (-57755340457975968025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (57755340457975968025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G006082F03AtanH1 = N3.frac (1927173591218030949671344974253719033583464740060212063886343153233988194126648165626355162717791) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_c96fd9fbbd730973
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G006082F03AtanH2 = N3.frac (19129029841710766308411765758877923913623017076868948344658700260541158637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_eb5d8ddff2fcc07b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-57755340457975968025 : Int) * (19129029841710766308411765758877923913623017076868948344658700260541158637 : Int) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (-220960726227757489787893422712757327569418785048833995557672574342886558226705683427032916385 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G006082F03AtanDown ^ 2)) * q11EdgeS001G006082F03AtanH2) = N3.frac (-220960726227757489787893422712757327569418785048833995557672574342886558226705683427032916385) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 312 : Nat) : Int) + (-220960726227757489787893422712757327569418785048833995557672574342886558226705683427032916385 : Int) * 3) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (1927173591218030949671344974253719033583464740060212063886343153233988194126648165626355162717791 : Int) * 3 * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G006082F03AtanDown ^ 2)) * q11EdgeS001G006082F03AtanH2)) = N3.frac (1927173591218030949671344974253719033583464740060212063886343153233988194126648165626355162717791) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1927173591218030949671344974253719033583464740060212063886343153233988194126648165626355162717791 : Int) * ((693 * 2 ^ 312 : Nat) : Int) = (1927173591218030949671344974253719033583464740060212063886343153233988194126648165626355162717791 : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G006082F03AtanDown ^ 2)) * q11EdgeS001G006082F03AtanH2)) = q11EdgeS001G006082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G006082F03AtanDown ^ 2) 1 4 q11EdgeS001G006082F03AtanH2 q11EdgeS001G006082F03AtanH1 q11EdgeS001G006082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_02fe2371273e6dd0 : q11EdgeS001G006082F03AtanH0 = N3.frac (1747446474255605524440380901741314100423659946022881546699658320978189419772556847817042837168170936621703487902973270457) (((693 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G006082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082F03AtanH0_exact : hsum (-q11EdgeS001G006082F03AtanDown ^ 2) 0 6 = q11EdgeS001G006082F03AtanH0 := by
  have hBridge1 : q11EdgeS001G006082F03AtanDown = N3.frac (7599693445) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7599693445 : Int) * (7599693445 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (57755340457975968025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G006082F03AtanDown * q11EdgeS001G006082F03AtanDown) = N3.frac (57755340457975968025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082F03AtanDown ^ 2) = (q11EdgeS001G006082F03AtanDown * q11EdgeS001G006082F03AtanDown) := pow_two q11EdgeS001G006082F03AtanDown
  have hBridge8 : (q11EdgeS001G006082F03AtanDown ^ 2) = N3.frac (57755340457975968025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G006082F03AtanDown ^ 2)) = N3.frac (-57755340457975968025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (57755340457975968025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G006082F03AtanH0 = N3.frac (1747446474255605524440380901741314100423659946022881546699658320978189419772556847817042837168170936621703487902973270457) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_02fe2371273e6dd0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G006082F03AtanH1 = N3.frac (1927173591218030949671344974253719033583464740060212063886343153233988194126648165626355162717791) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_c96fd9fbbd730973
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-57755340457975968025 : Int) * (1927173591218030949671344974253719033583464740060212063886343153233988194126648165626355162717791 : Int) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (-111304566882417582619084780255459059236650100801943917184388086916832236887437220402699768484841879352076723114632775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G006082F03AtanDown ^ 2)) * q11EdgeS001G006082F03AtanH1) = N3.frac (-111304566882417582619084780255459059236650100801943917184388086916832236887437220402699768484841879352076723114632775) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 390 : Nat) : Int) + (-111304566882417582619084780255459059236650100801943917184388086916832236887437220402699768484841879352076723114632775 : Int) * 1) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (1747446474255605524440380901741314100423659946022881546699658320978189419772556847817042837168170936621703487902973270457 : Int) * 1 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G006082F03AtanDown ^ 2)) * q11EdgeS001G006082F03AtanH1)) = N3.frac (1747446474255605524440380901741314100423659946022881546699658320978189419772556847817042837168170936621703487902973270457) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1747446474255605524440380901741314100423659946022881546699658320978189419772556847817042837168170936621703487902973270457 : Int) * ((693 * 2 ^ 390 : Nat) : Int) = (1747446474255605524440380901741314100423659946022881546699658320978189419772556847817042837168170936621703487902973270457 : Int) * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G006082F03AtanDown ^ 2)) * q11EdgeS001G006082F03AtanH1)) = q11EdgeS001G006082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G006082F03AtanDown ^ 2) 0 5 q11EdgeS001G006082F03AtanH1 q11EdgeS001G006082F03AtanH0 q11EdgeS001G006082F03AtanH1_exact hBridge33
theorem q11EdgeS001G006082F03AtanP0_exact : (q11EdgeS001G006082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G006082F03AtanP0 := by
  have hBridge1 : q11EdgeS001G006082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G006082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_513a7814e71c9edf : q11EdgeS001G006082F03AtanP1 = N3.frac (57755340457975968025) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G006082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082F03AtanP1_exact : (q11EdgeS001G006082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G006082F03AtanP1 := by
  have hBridge1 : q11EdgeS001G006082F03AtanP1 = N3.frac (57755340457975968025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_513a7814e71c9edf
  have hBridge2 : q11EdgeS001G006082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G006082F03AtanDown = N3.frac (7599693445) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7599693445 : Int) * (7599693445 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (57755340457975968025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G006082F03AtanDown * q11EdgeS001G006082F03AtanDown) = N3.frac (57755340457975968025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082F03AtanDown ^ 2) = (q11EdgeS001G006082F03AtanDown * q11EdgeS001G006082F03AtanDown) := pow_two q11EdgeS001G006082F03AtanDown
  have hBridge10 : (q11EdgeS001G006082F03AtanDown ^ 2) = N3.frac (57755340457975968025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (57755340457975968025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (57755340457975968025 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G006082F03AtanP0 * (q11EdgeS001G006082F03AtanDown ^ 2)) = N3.frac (57755340457975968025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (57755340457975968025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (57755340457975968025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G006082F03AtanP0 * (q11EdgeS001G006082F03AtanDown ^ 2)) = q11EdgeS001G006082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082F03AtanDown ^ 2) 0 q11EdgeS001G006082F03AtanP0 q11EdgeS001G006082F03AtanP1 q11EdgeS001G006082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_15f8799514f35af0 : q11EdgeS001G006082F03AtanP2 = N3.frac (3335679351416715699967994288435822400625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G006082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082F03AtanP2_exact : (q11EdgeS001G006082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G006082F03AtanP2 := by
  have hBridge1 : q11EdgeS001G006082F03AtanP2 = N3.frac (3335679351416715699967994288435822400625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_15f8799514f35af0
  have hBridge2 : q11EdgeS001G006082F03AtanP1 = N3.frac (57755340457975968025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_513a7814e71c9edf
  have hBridge3 : q11EdgeS001G006082F03AtanDown = N3.frac (7599693445) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7599693445 : Int) * (7599693445 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (57755340457975968025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G006082F03AtanDown * q11EdgeS001G006082F03AtanDown) = N3.frac (57755340457975968025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082F03AtanDown ^ 2) = (q11EdgeS001G006082F03AtanDown * q11EdgeS001G006082F03AtanDown) := pow_two q11EdgeS001G006082F03AtanDown
  have hBridge10 : (q11EdgeS001G006082F03AtanDown ^ 2) = N3.frac (57755340457975968025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (57755340457975968025 : Int) * (57755340457975968025 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (3335679351416715699967994288435822400625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G006082F03AtanP1 * (q11EdgeS001G006082F03AtanDown ^ 2)) = N3.frac (3335679351416715699967994288435822400625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3335679351416715699967994288435822400625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (3335679351416715699967994288435822400625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G006082F03AtanP1 * (q11EdgeS001G006082F03AtanDown ^ 2)) = q11EdgeS001G006082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082F03AtanDown ^ 2) 1 q11EdgeS001G006082F03AtanP1 q11EdgeS001G006082F03AtanP2 q11EdgeS001G006082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_8fc79de466993456 : q11EdgeS001G006082F03AtanP3 = N3.frac (192653296599712876921064027105726636691779914513213740015625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G006082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082F03AtanP3_exact : (q11EdgeS001G006082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G006082F03AtanP3 := by
  have hBridge1 : q11EdgeS001G006082F03AtanP3 = N3.frac (192653296599712876921064027105726636691779914513213740015625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_8fc79de466993456
  have hBridge2 : q11EdgeS001G006082F03AtanP2 = N3.frac (3335679351416715699967994288435822400625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_15f8799514f35af0
  have hBridge3 : q11EdgeS001G006082F03AtanDown = N3.frac (7599693445) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7599693445 : Int) * (7599693445 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (57755340457975968025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G006082F03AtanDown * q11EdgeS001G006082F03AtanDown) = N3.frac (57755340457975968025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082F03AtanDown ^ 2) = (q11EdgeS001G006082F03AtanDown * q11EdgeS001G006082F03AtanDown) := pow_two q11EdgeS001G006082F03AtanDown
  have hBridge10 : (q11EdgeS001G006082F03AtanDown ^ 2) = N3.frac (57755340457975968025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3335679351416715699967994288435822400625 : Int) * (57755340457975968025 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (192653296599712876921064027105726636691779914513213740015625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G006082F03AtanP2 * (q11EdgeS001G006082F03AtanDown ^ 2)) = N3.frac (192653296599712876921064027105726636691779914513213740015625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (192653296599712876921064027105726636691779914513213740015625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (192653296599712876921064027105726636691779914513213740015625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G006082F03AtanP2 * (q11EdgeS001G006082F03AtanDown ^ 2)) = q11EdgeS001G006082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082F03AtanDown ^ 2) 2 q11EdgeS001G006082F03AtanP2 q11EdgeS001G006082F03AtanP3 q11EdgeS001G006082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_914cb46d8278cfad : q11EdgeS001G006082F03AtanP4 = N3.frac (11126756735467841112415151792242437175940219627826983956714836424886538000390625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G006082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082F03AtanP4_exact : (q11EdgeS001G006082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G006082F03AtanP4 := by
  have hBridge1 : q11EdgeS001G006082F03AtanP4 = N3.frac (11126756735467841112415151792242437175940219627826983956714836424886538000390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_914cb46d8278cfad
  have hBridge2 : q11EdgeS001G006082F03AtanP3 = N3.frac (192653296599712876921064027105726636691779914513213740015625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_8fc79de466993456
  have hBridge3 : q11EdgeS001G006082F03AtanDown = N3.frac (7599693445) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7599693445 : Int) * (7599693445 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (57755340457975968025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G006082F03AtanDown * q11EdgeS001G006082F03AtanDown) = N3.frac (57755340457975968025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082F03AtanDown ^ 2) = (q11EdgeS001G006082F03AtanDown * q11EdgeS001G006082F03AtanDown) := pow_two q11EdgeS001G006082F03AtanDown
  have hBridge10 : (q11EdgeS001G006082F03AtanDown ^ 2) = N3.frac (57755340457975968025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (192653296599712876921064027105726636691779914513213740015625 : Int) * (57755340457975968025 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (11126756735467841112415151792242437175940219627826983956714836424886538000390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G006082F03AtanP3 * (q11EdgeS001G006082F03AtanDown ^ 2)) = N3.frac (11126756735467841112415151792242437175940219627826983956714836424886538000390625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11126756735467841112415151792242437175940219627826983956714836424886538000390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (11126756735467841112415151792242437175940219627826983956714836424886538000390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G006082F03AtanP3 * (q11EdgeS001G006082F03AtanDown ^ 2)) = q11EdgeS001G006082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082F03AtanDown ^ 2) 3 q11EdgeS001G006082F03AtanP3 q11EdgeS001G006082F03AtanP4 q11EdgeS001G006082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_406ab9de03c4900a : q11EdgeS001G006082F03AtanP5 = N3.frac (642629623450022409418088697627793309254611055416290243179778865556328374202423121207344312509765625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G006082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082F03AtanP5_exact : (q11EdgeS001G006082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G006082F03AtanP5 := by
  have hBridge1 : q11EdgeS001G006082F03AtanP5 = N3.frac (642629623450022409418088697627793309254611055416290243179778865556328374202423121207344312509765625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_406ab9de03c4900a
  have hBridge2 : q11EdgeS001G006082F03AtanP4 = N3.frac (11126756735467841112415151792242437175940219627826983956714836424886538000390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_914cb46d8278cfad
  have hBridge3 : q11EdgeS001G006082F03AtanDown = N3.frac (7599693445) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7599693445 : Int) * (7599693445 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (57755340457975968025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G006082F03AtanDown * q11EdgeS001G006082F03AtanDown) = N3.frac (57755340457975968025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082F03AtanDown ^ 2) = (q11EdgeS001G006082F03AtanDown * q11EdgeS001G006082F03AtanDown) := pow_two q11EdgeS001G006082F03AtanDown
  have hBridge10 : (q11EdgeS001G006082F03AtanDown ^ 2) = N3.frac (57755340457975968025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11126756735467841112415151792242437175940219627826983956714836424886538000390625 : Int) * (57755340457975968025 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (642629623450022409418088697627793309254611055416290243179778865556328374202423121207344312509765625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G006082F03AtanP4 * (q11EdgeS001G006082F03AtanDown ^ 2)) = N3.frac (642629623450022409418088697627793309254611055416290243179778865556328374202423121207344312509765625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (642629623450022409418088697627793309254611055416290243179778865556328374202423121207344312509765625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (642629623450022409418088697627793309254611055416290243179778865556328374202423121207344312509765625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G006082F03AtanP4 * (q11EdgeS001G006082F03AtanDown ^ 2)) = q11EdgeS001G006082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082F03AtanDown ^ 2) 4 q11EdgeS001G006082F03AtanP4 q11EdgeS001G006082F03AtanP5 q11EdgeS001G006082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_8996674d8d739041 : q11EdgeS001G006082F03AtanP6 = N3.frac (37115292690736941144626168042842444267125370023825373832673252979641914462303993529320547501643185253325529375244140625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G006082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082F03AtanP6_exact : (q11EdgeS001G006082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G006082F03AtanP6 := by
  have hBridge1 : q11EdgeS001G006082F03AtanP6 = N3.frac (37115292690736941144626168042842444267125370023825373832673252979641914462303993529320547501643185253325529375244140625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_8996674d8d739041
  have hBridge2 : q11EdgeS001G006082F03AtanP5 = N3.frac (642629623450022409418088697627793309254611055416290243179778865556328374202423121207344312509765625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_406ab9de03c4900a
  have hBridge3 : q11EdgeS001G006082F03AtanDown = N3.frac (7599693445) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7599693445 : Int) * (7599693445 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (57755340457975968025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G006082F03AtanDown * q11EdgeS001G006082F03AtanDown) = N3.frac (57755340457975968025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082F03AtanDown ^ 2) = (q11EdgeS001G006082F03AtanDown * q11EdgeS001G006082F03AtanDown) := pow_two q11EdgeS001G006082F03AtanDown
  have hBridge10 : (q11EdgeS001G006082F03AtanDown ^ 2) = N3.frac (57755340457975968025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (642629623450022409418088697627793309254611055416290243179778865556328374202423121207344312509765625 : Int) * (57755340457975968025 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (37115292690736941144626168042842444267125370023825373832673252979641914462303993529320547501643185253325529375244140625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G006082F03AtanP5 * (q11EdgeS001G006082F03AtanDown ^ 2)) = N3.frac (37115292690736941144626168042842444267125370023825373832673252979641914462303993529320547501643185253325529375244140625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (37115292690736941144626168042842444267125370023825373832673252979641914462303993529320547501643185253325529375244140625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (37115292690736941144626168042842444267125370023825373832673252979641914462303993529320547501643185253325529375244140625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G006082F03AtanP5 * (q11EdgeS001G006082F03AtanDown ^ 2)) = q11EdgeS001G006082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082F03AtanDown ^ 2) 5 q11EdgeS001G006082F03AtanP5 q11EdgeS001G006082F03AtanP6 q11EdgeS001G006082F03AtanP5_exact hBridge19
def q11EdgeS001G006082F03AtanSeries : QI := ⟨((52177464355006726780607316241280017366533032137217618110354379750790577591394560649706358511019060863198008620184710879539223517015634026663279556031823655 : Rat) / (9009 * 2 ^ 507)), ((52177464358439811825748914948357170681990374030546943635327251950588973436278318326829940368343302905439819059876837657133323694324855940741540115397591257 : Rat) / (9009 * 2 ^ 507))⟩
def q11EdgeS001G006082F03AtanShifted : QI := ⟨((52177464355006726780607316241280017366533032137217618110354379750790577591394560649706358511019060863198008620184710879539223517015634026663279556031823655 : Rat) / (9009 * 2 ^ 507)), ((52177464358439811825748914948357170681990374030546943635327251950588973436278318326829940368343302905439819059876837657133323694324855940741540115397591257 : Rat) / (9009 * 2 ^ 507))⟩
def q11EdgeS001G006082F03AtanPositive : QI := ⟨((560487176716561069702847581270712359837717478402712464826960089080581762126446276163194006180079255969538636054570537043751273676239639328334524680245192951558317132132471 : Rat) / (859165191650390625 * 2 ^ 507)), ((560487176716888474208006499969830059676728154836248042945556881134108798515367531247769425248919517276664259166984051365147948460440740885980357223472176190336542028681097 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS001G006082F03AtanValue : QI := ⟨((1711910407359 : Rat) / 1099511627776), ((1711910407361 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_145842cf06c1d8e0 : q11EdgeS001G006082F03AtanSeries.lo = N3.frac (52177464355006726780607316241280017366533032137217618110354379750790577591394560649706358511019060863198008620184710879539223517015634026663279556031823655) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G006082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_69d77413f154ef9e : q11EdgeS001G006082F03AtanSeries.hi = N3.frac (52177464358439811825748914948357170681990374030546943635327251950588973436278318326829940368343302905439819059876837657133323694324855940741540115397591257) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G006082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082F03AtanSeries_exact : atser q11EdgeS001G006082F03AtanRatio = q11EdgeS001G006082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G006082F03AtanRatio q11EdgeS001G006082F03AtanDown q11EdgeS001G006082F03AtanUp q11EdgeS001G006082F03AtanH0 q11EdgeS001G006082F03AtanP6 q11EdgeS001G006082F03AtanSeries
    q11EdgeS001G006082F03AtanDown_exact q11EdgeS001G006082F03AtanUp_exact q11EdgeS001G006082F03AtanH0_exact q11EdgeS001G006082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G006082F03AtanDown = N3.frac (7599693445) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G006082F03AtanUp = N3.frac (15199386891) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G006082F03AtanH0 = N3.frac (1747446474255605524440380901741314100423659946022881546699658320978189419772556847817042837168170936621703487902973270457) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_02fe2371273e6dd0
  have hBridge7 : q11EdgeS001G006082F03AtanP6 = N3.frac (37115292690736941144626168042842444267125370023825373832673252979641914462303993529320547501643185253325529375244140625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_8996674d8d739041
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (7599693445 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7599693445 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G006082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (7599693445 : Int) * (1747446474255605524440380901741314100423659946022881546699658320978189419772556847817042837168170936621703487902973270457 : Int) * (((693 * 2 ^ 429 : Nat) : Int) : Int) = (13280057515888686558595350032266653854675760214699146710464854725677652121413853667245043008911151029683470441749862759502275054365 : Int) * 549755813888 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G006082F03AtanDown * q11EdgeS001G006082F03AtanH0) = N3.frac (13280057515888686558595350032266653854675760214699146710464854725677652121413853667245043008911151029683470441749862759502275054365) (((693 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (7599693445 : Int) * (37115292690736941144626168042842444267125370023825373832673252979641914462303993529320547501643185253325529375244140625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (282064846571049943836166286250658202864650503563265187340841447496211375786422359222099780152048841698618690044197840782470703125 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G006082F03AtanDown * q11EdgeS001G006082F03AtanP6) = N3.frac (282064846571049943836166286250658202864650503563265187340841447496211375786422359222099780152048841698618690044197840782470703125) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (282064846571049943836166286250658202864650503563265187340841447496211375786422359222099780152048841698618690044197840782470703125 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (282064846571049943836166286250658202864650503563265187340841447496211375786422359222099780152048841698618690044197840782470703125 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G006082F03AtanDown * q11EdgeS001G006082F03AtanP6) / (13 : Rat)) = N3.frac (282064846571049943836166286250658202864650503563265187340841447496211375786422359222099780152048841698618690044197840782470703125) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((13280057515888686558595350032266653854675760214699146710464854725677652121413853667245043008911151029683470441749862759502275054365 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (282064846571049943836166286250658202864650503563265187340841447496211375786422359222099780152048841698618690044197840782470703125 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (52177464355006726780607316241280017366533032137217618110354379750790577591394560649706358511019060863198008620184710879539223517015634026663279556031823655 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G006082F03AtanDown * q11EdgeS001G006082F03AtanH0) - ((q11EdgeS001G006082F03AtanDown * q11EdgeS001G006082F03AtanP6) / (13 : Rat))) = N3.frac (52177464355006726780607316241280017366533032137217618110354379750790577591394560649706358511019060863198008620184710879539223517015634026663279556031823655) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((13280057515888686558595350032266653854675760214699146710464854725677652121413853667245043008911151029683470441749862759502275054365 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (282064846571049943836166286250658202864650503563265187340841447496211375786422359222099780152048841698618690044197840782470703125 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (52177464355006726780607707183157364841755189063690361522623550156388516276944215055952588259985900844587890450480001619233817802520035284870604060426354905 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G006082F03AtanDown * q11EdgeS001G006082F03AtanH0) + ((q11EdgeS001G006082F03AtanDown * q11EdgeS001G006082F03AtanP6) / (13 : Rat))) = N3.frac (52177464355006726780607707183157364841755189063690361522623550156388516276944215055952588259985900844587890450480001619233817802520035284870604060426354905) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((15199386891 : Int) * 549755813888 - (7599693445 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G006082F03AtanUp - q11EdgeS001G006082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((52177464355006726780607707183157364841755189063690361522623550156388516276944215055952588259985900844587890450480001619233817802520035284870604060426354905 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 507 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (52177464358439811825748914948357170681990374030546943635327251950588973436278318326829940368343302905439819059876837657133323694324855940741540115397591257 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G006082F03AtanDown * q11EdgeS001G006082F03AtanH0) + ((q11EdgeS001G006082F03AtanDown * q11EdgeS001G006082F03AtanP6) / (13 : Rat))) + (q11EdgeS001G006082F03AtanUp - q11EdgeS001G006082F03AtanDown)) = N3.frac (52177464358439811825748914948357170681990374030546943635327251950588973436278318326829940368343302905439819059876837657133323694324855940741540115397591257) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G006082F03AtanSeries.lo = N3.frac (52177464355006726780607316241280017366533032137217618110354379750790577591394560649706358511019060863198008620184710879539223517015634026663279556031823655) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_145842cf06c1d8e0
  have hBridge52 : q11EdgeS001G006082F03AtanSeries.hi = N3.frac (52177464358439811825748914948357170681990374030546943635327251950588973436278318326829940368343302905439819059876837657133323694324855940741540115397591257) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_69d77413f154ef9e
  have hInt53 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (52177464355006726780607316241280017366533032137217618110354379750790577591394560649706358511019060863198008620184710879539223517015634026663279556031823655 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (52177464355006726780607316241280017366533032137217618110354379750790577591394560649706358511019060863198008620184710879539223517015634026663279556031823655 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G006082F03AtanDown * q11EdgeS001G006082F03AtanH0) - ((q11EdgeS001G006082F03AtanDown * q11EdgeS001G006082F03AtanP6) / (13 : Rat))) = q11EdgeS001G006082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (52177464358439811825748914948357170681990374030546943635327251950588973436278318326829940368343302905439819059876837657133323694324855940741540115397591257 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (52177464358439811825748914948357170681990374030546943635327251950588973436278318326829940368343302905439819059876837657133323694324855940741540115397591257 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G006082F03AtanDown * q11EdgeS001G006082F03AtanH0) + ((q11EdgeS001G006082F03AtanDown * q11EdgeS001G006082F03AtanP6) / (13 : Rat))) + (q11EdgeS001G006082F03AtanUp - q11EdgeS001G006082F03AtanDown)) = q11EdgeS001G006082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_09ae811f4fd6f795 : q11EdgeS001G006082F03AtanShifted.lo = N3.frac (52177464355006726780607316241280017366533032137217618110354379750790577591394560649706358511019060863198008620184710879539223517015634026663279556031823655) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G006082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_42c3e6813859f4ad : q11EdgeS001G006082F03AtanShifted.hi = N3.frac (52177464358439811825748914948357170681990374030546943635327251950588973436278318326829940368343302905439819059876837657133323694324855940741540115397591257) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G006082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082F03AtanShifted_exact : atanS q11EdgeS001G006082F03AtanReduced = q11EdgeS001G006082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G006082F03AtanReduced q11EdgeS001G006082F03AtanRatio q11EdgeS001G006082F03AtanIndex q11EdgeS001G006082F03AtanSeries q11EdgeS001G006082F03AtanShifted
    q11EdgeS001G006082F03AtanIndex_exact q11EdgeS001G006082F03AtanRatio_exact q11EdgeS001G006082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G006082F03AtanSeries.lo = N3.frac (52177464355006726780607316241280017366533032137217618110354379750790577591394560649706358511019060863198008620184710879539223517015634026663279556031823655) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_145842cf06c1d8e0
  have hBridge5 : q11EdgeS001G006082F03AtanSeries.hi = N3.frac (52177464358439811825748914948357170681990374030546943635327251950588973436278318326829940368343302905439819059876837657133323694324855940741540115397591257) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_69d77413f154ef9e
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (52177464355006726780607316241280017366533032137217618110354379750790577591394560649706358511019060863198008620184710879539223517015634026663279556031823655 : Int) * 1) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (52177464355006726780607316241280017366533032137217618110354379750790577591394560649706358511019060863198008620184710879539223517015634026663279556031823655 : Int) * 1 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G006082F03AtanSeries.lo) = N3.frac (52177464355006726780607316241280017366533032137217618110354379750790577591394560649706358511019060863198008620184710879539223517015634026663279556031823655) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (52177464358439811825748914948357170681990374030546943635327251950588973436278318326829940368343302905439819059876837657133323694324855940741540115397591257 : Int) * 1) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (52177464358439811825748914948357170681990374030546943635327251950588973436278318326829940368343302905439819059876837657133323694324855940741540115397591257 : Int) * 1 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G006082F03AtanSeries.hi) = N3.frac (52177464358439811825748914948357170681990374030546943635327251950588973436278318326829940368343302905439819059876837657133323694324855940741540115397591257) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G006082F03AtanShifted.lo = N3.frac (52177464355006726780607316241280017366533032137217618110354379750790577591394560649706358511019060863198008620184710879539223517015634026663279556031823655) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_09ae811f4fd6f795
  have hBridge17 : q11EdgeS001G006082F03AtanShifted.hi = N3.frac (52177464358439811825748914948357170681990374030546943635327251950588973436278318326829940368343302905439819059876837657133323694324855940741540115397591257) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_42c3e6813859f4ad
  have hInt18 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (52177464355006726780607316241280017366533032137217618110354379750790577591394560649706358511019060863198008620184710879539223517015634026663279556031823655 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (52177464355006726780607316241280017366533032137217618110354379750790577591394560649706358511019060863198008620184710879539223517015634026663279556031823655 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G006082F03AtanSeries.lo) = q11EdgeS001G006082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (52177464358439811825748914948357170681990374030546943635327251950588973436278318326829940368343302905439819059876837657133323694324855940741540115397591257 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (52177464358439811825748914948357170681990374030546943635327251950588973436278318326829940368343302905439819059876837657133323694324855940741540115397591257 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G006082F03AtanSeries.hi) = q11EdgeS001G006082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G006082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_a6b0f0ccf8cf1438 : q11EdgeS001G006082F03AtanPositive.lo = N3.frac (560487176716561069702847581270712359837717478402712464826960089080581762126446276163194006180079255969538636054570537043751273676239639328334524680245192951558317132132471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G006082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d0d7028f604c62f5 : q11EdgeS001G006082F03AtanPositive.hi = N3.frac (560487176716888474208006499969830059676728154836248042945556881134108798515367531247769425248919517276664259166984051365147948460440740885980357223472176190336542028681097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G006082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082F03AtanPositive_exact : atanP q11EdgeS001G006082F03AtanMagnitude = q11EdgeS001G006082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G006082F03AtanMagnitude q11EdgeS001G006082F03AtanReduced q11EdgeS001G006082F03AtanShifted q11EdgeS001G006082F03AtanPositive
    q11EdgeS001G006082F03AtanReduced_exact q11EdgeS001G006082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G006082F03AtanMagnitude = N3.frac (29553322740861342027261) (408538095350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (408538095350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 408538095349999999999 rfl
  have hInt7 : (1 : Int) * 408538095350000000000 < (29553322740861342027261 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29144784645511342027260 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G006082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G006082F03AtanShifted.lo = N3.frac (52177464355006726780607316241280017366533032137217618110354379750790577591394560649706358511019060863198008620184710879539223517015634026663279556031823655) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_09ae811f4fd6f795
  have hBridge24 : q11EdgeS001G006082F03AtanShifted.hi = N3.frac (52177464358439811825748914948357170681990374030546943635327251950588973436278318326829940368343302905439819059876837657133323694324855940741540115397591257) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_42c3e6813859f4ad
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) - (52177464358439811825748914948357170681990374030546943635327251950588973436278318326829940368343302905439819059876837657133323694324855940741540115397591257 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (560487176716561069702847581270712359837717478402712464826960089080581762126446276163194006180079255969538636054570537043751273676239639328334524680245192951558317132132471 : Int) * 100000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G006082F03AtanShifted.hi) = N3.frac (560487176716561069702847581270712359837717478402712464826960089080581762126446276163194006180079255969538636054570537043751273676239639328334524680245192951558317132132471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) - (52177464355006726780607316241280017366533032137217618110354379750790577591394560649706358511019060863198008620184710879539223517015634026663279556031823655 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (560487176716888474208006499969830059676728154836248042945556881134108798515367531247769425248919517276664259166984051365147948460440740885980357223472176190336542028681097 : Int) * 200000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G006082F03AtanShifted.lo) = N3.frac (560487176716888474208006499969830059676728154836248042945556881134108798515367531247769425248919517276664259166984051365147948460440740885980357223472176190336542028681097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G006082F03AtanPositive.lo = N3.frac (560487176716561069702847581270712359837717478402712464826960089080581762126446276163194006180079255969538636054570537043751273676239639328334524680245192951558317132132471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a6b0f0ccf8cf1438
  have hBridge46 : q11EdgeS001G006082F03AtanPositive.hi = N3.frac (560487176716888474208006499969830059676728154836248042945556881134108798515367531247769425248919517276664259166984051365147948460440740885980357223472176190336542028681097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d0d7028f604c62f5
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (560487176716561069702847581270712359837717478402712464826960089080581762126446276163194006180079255969538636054570537043751273676239639328334524680245192951558317132132471 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (560487176716561069702847581270712359837717478402712464826960089080581762126446276163194006180079255969538636054570537043751273676239639328334524680245192951558317132132471 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G006082F03AtanShifted.hi) = q11EdgeS001G006082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (560487176716888474208006499969830059676728154836248042945556881134108798515367531247769425248919517276664259166984051365147948460440740885980357223472176190336542028681097 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (560487176716888474208006499969830059676728154836248042945556881134108798515367531247769425248919517276664259166984051365147948460440740885980357223472176190336542028681097 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G006082F03AtanShifted.lo) = q11EdgeS001G006082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G006082F03AtanValue_exact : atanI q11EdgeS001G006082F03AtanArgument = q11EdgeS001G006082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G006082F03AtanArgument q11EdgeS001G006082F03AtanMagnitude q11EdgeS001G006082F03AtanPositive q11EdgeS001G006082F03AtanValue
    q11EdgeS001G006082F03AtanMagnitude_exact q11EdgeS001G006082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G006082F03AtanArgument = N3.frac (29553322740861342027261) (408538095350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (408538095350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 408538095349999999999 rfl
  have hInt7 : (0 : Int) * 408538095350000000000 ≤ (29553322740861342027261 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29553322740861342027261 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G006082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G006082F03AtanPositive.lo = N3.frac (560487176716561069702847581270712359837717478402712464826960089080581762126446276163194006180079255969538636054570537043751273676239639328334524680245192951558317132132471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a6b0f0ccf8cf1438
  have hBridge10 : q11EdgeS001G006082F03AtanPositive.hi = N3.frac (560487176716888474208006499969830059676728154836248042945556881134108798515367531247769425248919517276664259166984051365147948460440740885980357223472176190336542028681097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d0d7028f604c62f5
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1711910407359 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (560487176716561069702847581270712359837717478402712464826960089080581762126446276163194006180079255969538636054570537043751273676239639328334524680245192951558317132132471 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 175270867435773105323331060055935868941030423997314429136752440129160279026618795227259525589942557139152201839987576161159210758557939105919934213090385742201263275114496 rfl
  have hInt13 : (560487176716561069702847581270712359837717478402712464826960089080581762126446276163194006180079255969538636054570537043751273676239639328334524680245192951558317132132471 : Int) * 1099511627776 < ((1711910407359 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 184714190993625602036884100817109062239630320543725252118801416501431388109730241210037596746044632213537472687663652839353951646494325371831978690384814257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS001G006082F03AtanPositive.lo) = N3.frac (1711910407359) 1099511627776 := root129_rdn_cert (1711910407359 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1711910407361 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (560487176716888474208006499969830059676728154836248042945556881134108798515367531247769425248919517276664259166984051365147948460440740885980357223472176190336542028681097 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 175270869414852886394062424186492928639915451443841155666492085506562802616705329007868313576838703834533090851882264931292749732964112734382246024529727210190240871350271 rfl
  have hInt17 : (560487176716888474208006499969830059676728154836248042945556881134108798515367531247769425248919517276664259166984051365147948460440740885980357223472176190336542028681097 : Int) * 1099511627776 ≤ (1711910407361 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 184714189014545820966152736686552002540745293097198525589061771124028864519643707429428808759148485518156583675768964069220412672088151743369666878945472789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS001G006082F03AtanPositive.hi) = N3.frac (1711910407361) 1099511627776 := root129_rup_cert (1711910407361 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G006082F03AtanValue.lo = N3.frac (1711910407359) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G006082F03AtanValue.hi = N3.frac (1711910407361) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1711910407359 : Int) * 1099511627776 = (1711910407359 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G006082F03AtanPositive.lo) = q11EdgeS001G006082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1711910407361 : Int) * 1099511627776 = (1711910407361 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G006082F03AtanPositive.hi) = q11EdgeS001G006082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G006082F03 : EV := ⟨⟨((5173673413675 : Rat) / 1099511627776), ((2586836706841 : Rat) / 549755813888)⟩, ⟨((976136276339 : Rat) / 549755813888), ((1952272552679 : Rat) / 1099511627776)⟩, ⟨((1711910407359 : Rat) / 1099511627776), ((1711910407361 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G006082F03AtU_exact : edge q11EdgeS001G006082F03U q11EdgeS001G006082Y = q11EdgeS001G006082F03 := by
  refine q11Edge082_exact q11EdgeS001G006082F03U q11EdgeS001G006082Y q11EdgeS001G006082F03LogArgument q11EdgeS001G006082F03AtanArgument q11EdgeS001G006082F03LogValue q11EdgeS001G006082F03AtanValue q11EdgeS001G006082F03
    q11EdgeS001G006082F03LogArgument_exact q11EdgeS001G006082F03AtanArgument_exact q11EdgeS001G006082F03LogValue_exact q11EdgeS001G006082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G006082F03U = N3.frac (29553322740861342027261) (5006365377294567445000) := rfl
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
  have hInt18 : (0 : Int) * 5006365377294567445000 ≤ (29553322740861342027261 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29553322740861342027261 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G006082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1001273075458913489 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1001273075458913488 rfl
  have hInt22 : (0 : Int) * 1001273075458913489 ≤ (81707619070000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 81707619070000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G006082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G006082F03LogValue.lo = N3.frac (976136276339) (274877906944) := rfl
  have hBridge25 : q11EdgeS001G006082F03LogValue.hi = N3.frac (1952272552679) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (976136276339 : Int) * (549755813888 : Int) = (976136276339 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082F03LogValue.lo) = N3.frac (976136276339) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1952272552679 : Int) * (1099511627776 : Int) = (1952272552679 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082F03LogValue.hi) = N3.frac (1952272552679) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G006082F03AtanValue.lo = N3.frac (1711910407359) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G006082F03AtanValue.hi = N3.frac (1711910407361) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((976136276339 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (426380462451 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082F03LogValue.lo) - (1 : Rat)) = N3.frac (426380462451) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5006365377294567445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2752278472615279121246883676160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (29553322740861342027261 : Int) * (426380462451 : Int) * (2752278472615279121246883676160000 : Int) = (12600959417212113847652027028876711 : Int) * 5006365377294567445000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS001G006082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082F03LogValue.lo) - (1 : Rat))) = N3.frac (12600959417212113847652027028876711) (2752278472615279121246883676160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1001273075458913489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8600870226922747253896511488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (81707619070000000 : Int) * (1711910407359 : Int) * (8600870226922747253896511488 : Int) = (1092782214425450755751015625 : Int) * 1001273075458913489 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G006082Y * q11EdgeS001G006082F03AtanValue.lo) = N3.frac (1092782214425450755751015625) (8600870226922747253896511488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2752278472615279121246883676160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8600870226922747253896511488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2752278472615279121246883676160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((12600959417212113847652027028876711 : Int) * 8600870226922747253896511488 + (1092782214425450755751015625 : Int) * 2752278472615279121246883676160000) * (2752278472615279121246883676160000 : Int) = (12950649725828258089492352028876711 : Int) * 2752278472615279121246883676160000 * 8600870226922747253896511488 := rfl
  have hBridge57 : ((q11EdgeS001G006082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G006082Y * q11EdgeS001G006082F03AtanValue.lo)) = N3.frac (12950649725828258089492352028876711) (2752278472615279121246883676160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1952272552679 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (852760924903 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082F03LogValue.hi) - (1 : Rat)) = N3.frac (852760924903) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5006365377294567445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5504556945230558242493767352320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (29553322740861342027261 : Int) * (852760924903 : Int) * (5504556945230558242493767352320000 : Int) = (25201918834453781018044915399780683 : Int) * 5006365377294567445000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G006082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082F03LogValue.hi) - (1 : Rat))) = N3.frac (25201918834453781018044915399780683) (5504556945230558242493767352320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1001273075458913489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8600870226922747253896511488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (81707619070000000 : Int) * (1711910407361 : Int) * (8600870226922747253896511488 : Int) = (1092782214426727437298984375 : Int) * 1001273075458913489 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G006082Y * q11EdgeS001G006082F03AtanValue.hi) = N3.frac (1092782214426727437298984375) (8600870226922747253896511488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5504556945230558242493767352320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8600870226922747253896511488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5504556945230558242493767352320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((25201918834453781018044915399780683 : Int) * 8600870226922747253896511488 + (1092782214426727437298984375 : Int) * 5504556945230558242493767352320000) * (5504556945230558242493767352320000 : Int) = (25901299451686886577916265399780683 : Int) * 5504556945230558242493767352320000 * 8600870226922747253896511488 := rfl
  have hBridge77 : ((q11EdgeS001G006082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G006082Y * q11EdgeS001G006082F03AtanValue.hi)) = N3.frac (25901299451686886577916265399780683) (5504556945230558242493767352320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2752278472615279121246883676160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5173673413675 : Int) * 2752278472615279121246883676160000 ≤ (12950649725828258089492352028876711 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2530025612056969478708252939124736 rfl
  have hInt80 : (12950649725828258089492352028876711 : Int) * 1099511627776 < ((5173673413675 : Int)+1) * 2752278472615279121246883676160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 222252860558309642538630737035263 rfl
  have hBridge81 : (rdn ((q11EdgeS001G006082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G006082Y * q11EdgeS001G006082F03AtanValue.lo))) = N3.frac (5173673413675) 1099511627776 := root129_rdn_cert (5173673413675 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5504556945230558242493767352320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5173673413682 : Int)-1) * 5504556945230558242493767352320000 < (25901299451686886577916265399780683 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5425316318178091896042723641131007 rfl
  have hInt84 : (25901299451686886577916265399780683 : Int) * 1099511627776 ≤ (5173673413682 : Int) * 5504556945230558242493767352320000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79240627052466346451043711188992 rfl
  have hBridge85 : (rup ((q11EdgeS001G006082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G006082Y * q11EdgeS001G006082F03AtanValue.hi))) = N3.frac (5173673413682) 1099511627776 := root129_rup_cert (5173673413682 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G006082F03.g.lo = N3.frac (5173673413675) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5173673413675 : Int) * 1099511627776 = (5173673413675 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G006082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G006082Y * q11EdgeS001G006082F03AtanValue.lo))) = q11EdgeS001G006082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G006082F03.g.hi = N3.frac (2586836706841) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5173673413682 : Int) * 549755813888 = (2586836706841 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G006082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G006082Y * q11EdgeS001G006082F03AtanValue.hi))) = q11EdgeS001G006082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G006082F03.l.lo = N3.frac (976136276339) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (976136276339 : Int) * 549755813888 = (976136276339 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082F03LogValue.lo) = q11EdgeS001G006082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G006082F03.l.hi = N3.frac (1952272552679) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1952272552679 : Int) * 1099511627776 = (1952272552679 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082F03LogValue.hi) = q11EdgeS001G006082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G006082F03.a.lo = N3.frac (1711910407359) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1711910407359 : Int) * 1099511627776 = (1711910407359 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G006082F03AtanValue.lo = q11EdgeS001G006082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G006082F03.a.hi = N3.frac (1711910407361) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1711910407361 : Int) * 1099511627776 = (1711910407361 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G006082F03AtanValue.hi = q11EdgeS001G006082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G006082F03_exact : edge (q11EdgeS001G006082X + frequencyEdge 3) q11EdgeS001G006082Y = q11EdgeS001G006082F03 := by
  rw [q11EdgeS001G006082F03U_exact]
  exact q11EdgeS001G006082F03AtU_exact

end Li2Lean.P0.Q11Data
end
