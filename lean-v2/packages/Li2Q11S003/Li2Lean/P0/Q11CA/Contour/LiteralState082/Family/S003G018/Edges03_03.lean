/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G018.Coordinates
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
def q11EdgeS003G018082P03U : Rat := ((2210087375052131110119 : Rat) / 1271494614225837061250)
def q11EdgeS003G018082P03LogArgument : Rat := ((5025386088441959407766597197892239304194161 : Rat) / 1616698554005310210092928593234036251562500)
def q11EdgeS003G018082P03AtanArgument : Rat := ((736695791684043703373 : Rat) / 125122110612500000000)
theorem q11EdgeS003G018082P03U_exact : q11EdgeS003G018082X - pinnedEdge 3 = q11EdgeS003G018082P03U := by
  have hBridge1 : q11EdgeS003G018082X = N3.frac (12019086035773117093601) (5085978456903348245000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5085978456903348245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1271494614225837061250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12019086035773117093601 : Int) * 32 - (20 : Int) * 5085978456903348245000) * (1271494614225837061250 : Int) = (2210087375052131110119 : Int) * 5085978456903348245000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G018082X - pinnedEdge 3) = N3.frac (2210087375052131110119) (1271494614225837061250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G018082P03U = N3.frac (2210087375052131110119) (1271494614225837061250) := rfl
  have hInt9 : (1271494614225837061250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1271494614225837061250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2210087375052131110119 : Int) * 1271494614225837061250 = (2210087375052131110119 : Int) * 1271494614225837061250 := rfl
  have hBridge12 : (q11EdgeS003G018082X - pinnedEdge 3) = q11EdgeS003G018082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G018082P03LogArgument_exact : q11EdgeS003G018082P03U ^ 2 + q11EdgeS003G018082Y ^ 2 = q11EdgeS003G018082P03LogArgument := by
  have hBridge1 : q11EdgeS003G018082P03U = N3.frac (2210087375052131110119) (1271494614225837061250) := rfl
  have hInt2 : (1271494614225837061250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1271494614225837061250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1616698554005310210092928593234036251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2210087375052131110119 : Int) * (2210087375052131110119 : Int) * (1616698554005310210092928593234036251562500 : Int) = (4884486205364819241640190947892239304194161 : Int) * 1271494614225837061250 * 1271494614225837061250 := rfl
  have hBridge6 : (q11EdgeS003G018082P03U * q11EdgeS003G018082P03U) = N3.frac (4884486205364819241640190947892239304194161) (1616698554005310210092928593234036251562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P03U ^ 2) = (q11EdgeS003G018082P03U * q11EdgeS003G018082P03U) := pow_two q11EdgeS003G018082P03U
  have hBridge8 : (q11EdgeS003G018082P03U ^ 2) = N3.frac (4884486205364819241640190947892239304194161) (1616698554005310210092928593234036251562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082Y = N3.frac (300293065470000000) (1017195691380669649) := rfl
  have hInt10 : (1017195691380669649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1017195691380669649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1034687074563398534459474299669783201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (300293065470000000 : Int) * (300293065470000000 : Int) * (1034687074563398534459474299669783201 : Int) = (90175925169369706320900000000000000 : Int) * 1017195691380669649 * 1017195691380669649 := rfl
  have hBridge14 : (q11EdgeS003G018082Y * q11EdgeS003G018082Y) = N3.frac (90175925169369706320900000000000000) (1034687074563398534459474299669783201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G018082Y ^ 2) = (q11EdgeS003G018082Y * q11EdgeS003G018082Y) := pow_two q11EdgeS003G018082Y
  have hBridge16 : (q11EdgeS003G018082Y ^ 2) = N3.frac (90175925169369706320900000000000000) (1034687074563398534459474299669783201) := hBridge15.trans hBridge14
  have hInt17 : (1616698554005310210092928593234036251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1034687074563398534459474299669783201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1616698554005310210092928593234036251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((4884486205364819241640190947892239304194161 : Int) * 1034687074563398534459474299669783201 + (90175925169369706320900000000000000 : Int) * 1616698554005310210092928593234036251562500) * (1616698554005310210092928593234036251562500 : Int) = (5025386088441959407766597197892239304194161 : Int) * 1616698554005310210092928593234036251562500 * 1034687074563398534459474299669783201 := rfl
  have hBridge21 : ((q11EdgeS003G018082P03U ^ 2) + (q11EdgeS003G018082Y ^ 2)) = N3.frac (5025386088441959407766597197892239304194161) (1616698554005310210092928593234036251562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G018082P03LogArgument = N3.frac (5025386088441959407766597197892239304194161) (1616698554005310210092928593234036251562500) := rfl
  have hInt23 : (1616698554005310210092928593234036251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1616698554005310210092928593234036251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5025386088441959407766597197892239304194161 : Int) * 1616698554005310210092928593234036251562500 = (5025386088441959407766597197892239304194161 : Int) * 1616698554005310210092928593234036251562500 := rfl
  have hBridge26 : ((q11EdgeS003G018082P03U ^ 2) + (q11EdgeS003G018082Y ^ 2)) = q11EdgeS003G018082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G018082P03AtanArgument_exact : q11EdgeS003G018082P03U / q11EdgeS003G018082Y = q11EdgeS003G018082P03AtanArgument := by
  have hBridge1 : q11EdgeS003G018082P03U = N3.frac (2210087375052131110119) (1271494614225837061250) := rfl
  have hBridge2 : q11EdgeS003G018082Y = N3.frac (300293065470000000) (1017195691380669649) := rfl
  have hInt3 : (1271494614225837061250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1017195691380669649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (125122110612500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (300293065470000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2210087375052131110119 : Int) * 1017195691380669649 * (125122110612500000000 : Int) = (736695791684043703373 : Int) * 1271494614225837061250 * (300293065470000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G018082P03U / q11EdgeS003G018082Y) = N3.frac (736695791684043703373) (125122110612500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G018082P03AtanArgument = N3.frac (736695791684043703373) (125122110612500000000) := rfl
  have hInt10 : (125122110612500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (125122110612500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (736695791684043703373 : Int) * 125122110612500000000 = (736695791684043703373 : Int) * 125122110612500000000 := rfl
  have hBridge13 : (q11EdgeS003G018082P03U / q11EdgeS003G018082Y) = q11EdgeS003G018082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G018082P03LogK : Int := 2
def q11EdgeS003G018082P03LogDown : Rat := ((854437338459 : Rat) / 1099511627776)
def q11EdgeS003G018082P03LogUp : Rat := ((213609334615 : Rat) / 274877906944)
def q11EdgeS003G018082P03LogY : Rat := ((-245074289317 : Rat) / 1953948966235)
theorem q11EdgeS003G018082P03LogK_exact : logRed q11EdgeS003G018082P03LogArgument = q11EdgeS003G018082P03LogK := by
  have hBridge1 : q11EdgeS003G018082P03LogArgument = N3.frac (5025386088441959407766597197892239304194161) (1616698554005310210092928593234036251562500) := rfl
  have hInt2 : (1616698554005310210092928593234036251562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (181280168553711161744334228981529695062941 : Int) * 5025386088441959407766597197892239304194161 + (-563495795121024984770010290655726952183955 : Int) * 1616698554005310210092928593234036251562500 = 1 := rfl
  have hBridge4 : q11EdgeS003G018082P03LogArgument.num = (5025386088441959407766597197892239304194161 : Int) ∧ q11EdgeS003G018082P03LogArgument.den = (1616698554005310210092928593234036251562500 : Nat) := N3.canonical hInt2 (181280168553711161744334228981529695062941) (-563495795121024984770010290655726952183955) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 5025386088441959407766597197892239304194161 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (5025386088441959407766597197892239304194161 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 5025386088441959407766597197892239304194161 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1616698554005310210092928593234036251562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1616698554005310210092928593234036251562500 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1616698554005310210092928593234036251562500 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1616698554005310210092928593234036251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3233397108010620420185857186468072503125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5025386088441959407766597197892239304194161 : Int) * 1 * (3233397108010620420185857186468072503125000 : Int) = (5025386088441959407766597197892239304194161 : Int) * 1616698554005310210092928593234036251562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G018082P03LogArgument / pow2z (1 : Int)) = N3.frac (5025386088441959407766597197892239304194161) (3233397108010620420185857186468072503125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (3233397108010620420185857186468072503125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3233397108010620420185857186468072503124999 rfl
  have hInt41 : (4 : Int) * 3233397108010620420185857186468072503125000 < (5025386088441959407766597197892239304194161 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2142569833283396542556362847804427900082482 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G018082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G018082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G018082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 5025386088441959407766597197892239304194161 : Int) - (Nat.log2 1616698554005310210092928593234036251562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G018082P03LogArgument (1) he hBridge42
theorem q11EdgeS003G018082P03LogDown_exact : rdn (q11EdgeS003G018082P03LogArgument / pow2z q11EdgeS003G018082P03LogK) = q11EdgeS003G018082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G018082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G018082P03LogK]
  have hBridge8 : pow2z q11EdgeS003G018082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082P03LogArgument = N3.frac (5025386088441959407766597197892239304194161) (1616698554005310210092928593234036251562500) := rfl
  have hInt10 : (1616698554005310210092928593234036251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6466794216021240840371714372936145006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5025386088441959407766597197892239304194161 : Int) * 1 * (6466794216021240840371714372936145006250000 : Int) = (5025386088441959407766597197892239304194161 : Int) * 1616698554005310210092928593234036251562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G018082P03LogArgument / pow2z q11EdgeS003G018082P03LogK) = N3.frac (5025386088441959407766597197892239304194161) (6466794216021240840371714372936145006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6466794216021240840371714372936145006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (854437338459 : Int) * 6466794216021240840371714372936145006250000 ≤ (5025386088441959407766597197892239304194161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6439767874528116696500553292313664695865936 rfl
  have hInt18 : (5025386088441959407766597197892239304194161 : Int) * 1099511627776 < ((854437338459 : Int)+1) * 6466794216021240840371714372936145006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27026341493124143871161080622480310384063 rfl
  have hBridge19 : (rdn (q11EdgeS003G018082P03LogArgument / pow2z q11EdgeS003G018082P03LogK)) = N3.frac (854437338459) 1099511627776 := root129_rdn_cert (854437338459 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G018082P03LogDown = N3.frac (854437338459) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (854437338459 : Int) * 1099511627776 = (854437338459 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G018082P03LogArgument / pow2z q11EdgeS003G018082P03LogK)) = q11EdgeS003G018082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G018082P03LogUp_exact : rup (q11EdgeS003G018082P03LogArgument / pow2z q11EdgeS003G018082P03LogK) = q11EdgeS003G018082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G018082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G018082P03LogK]
  have hBridge8 : pow2z q11EdgeS003G018082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082P03LogArgument = N3.frac (5025386088441959407766597197892239304194161) (1616698554005310210092928593234036251562500) := rfl
  have hInt10 : (1616698554005310210092928593234036251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6466794216021240840371714372936145006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5025386088441959407766597197892239304194161 : Int) * 1 * (6466794216021240840371714372936145006250000 : Int) = (5025386088441959407766597197892239304194161 : Int) * 1616698554005310210092928593234036251562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G018082P03LogArgument / pow2z q11EdgeS003G018082P03LogK) = N3.frac (5025386088441959407766597197892239304194161) (6466794216021240840371714372936145006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6466794216021240840371714372936145006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((854437338460 : Int)-1) * 6466794216021240840371714372936145006250000 < (5025386088441959407766597197892239304194161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6439767874528116696500553292313664695865935 rfl
  have hInt18 : (5025386088441959407766597197892239304194161 : Int) * 1099511627776 ≤ (854437338460 : Int) * 6466794216021240840371714372936145006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27026341493124143871161080622480310384064 rfl
  have hBridge19 : (rup (q11EdgeS003G018082P03LogArgument / pow2z q11EdgeS003G018082P03LogK)) = N3.frac (854437338460) 1099511627776 := root129_rup_cert (854437338460 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G018082P03LogUp = N3.frac (213609334615) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (854437338460 : Int) * 274877906944 = (213609334615 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G018082P03LogArgument / pow2z q11EdgeS003G018082P03LogK)) = q11EdgeS003G018082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G018082P03LogY_exact : logCoordinate q11EdgeS003G018082P03LogDown = q11EdgeS003G018082P03LogY := by
  have hBridge1 : q11EdgeS003G018082P03LogDown = N3.frac (854437338459) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((854437338459 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-245074289317 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G018082P03LogDown - (1 : Rat)) = N3.frac (-245074289317) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((854437338459 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1953948966235 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G018082P03LogDown + (1 : Rat)) = N3.frac (1953948966235) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1953948966235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1953948966235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-245074289317 : Int) * 1099511627776 * (1953948966235 : Int) = (-245074289317 : Int) * 1099511627776 * (1953948966235 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G018082P03LogDown - (1 : Rat)) / (q11EdgeS003G018082P03LogDown + (1 : Rat))) = N3.frac (-245074289317) (1953948966235) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G018082P03LogDown = ((q11EdgeS003G018082P03LogDown - (1 : Rat)) / (q11EdgeS003G018082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G018082P03LogDown = N3.frac (-245074289317) (1953948966235) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G018082P03LogY = N3.frac (-245074289317) (1953948966235) := rfl
  have hInt23 : (1953948966235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1953948966235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-245074289317 : Int) * 1953948966235 = (-245074289317 : Int) * 1953948966235 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G018082P03LogDown = q11EdgeS003G018082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G018082P03LogH0 : Rat := ((7339520924009363237765411177946164576524458515852136915888690779503694476406854812361583040950338908660223755100434403634956 : Rat) / 7300870993968889031717610570033267481710893085428807865279704815059135287143779121387110440404658629060789082444008212890625)
def q11EdgeS003G018082P03LogH1 : Rat := ((643506900488837258236078099488079765883755556599580136933980639268320600733306808713225123555045379 : Rat) / 1912265727698304362330728624064028061143947773603757229033274125430057808908745968217618746503515625)
def q11EdgeS003G018082P03LogH2 : Rat := ((101312831836802054828608535835982402617988806663062648965732066294767639136 : Rat) / 500866296137858858205675638363870269994758841296163000321047897893243140625)
def q11EdgeS003G018082P03LogH3 : Rat := ((18973458344680593405168723320219564410400864037499 : Rat) / 131188381914271430124152190258807109921489429205625)
def q11EdgeS003G018082P03LogH4 : Rat := ((3867057714065197313978716 : Rat) / 34361249063857426530677025)
def q11EdgeS003G018082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G018082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G018082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G018082P03LogP1 : Rat := ((60061407284232620326489 : Rat) / 3817916562650825170075225)
def q11EdgeS003G018082P03LogP2 : Rat := ((3607372644962471264999639877708047848955067121 : Rat) / 14576486879363492236016910028756345546832158800625)
def q11EdgeS003G018082P03LogP3 : Rat := ((216663877655090465744728722355167511367470270293585071235177929268169 : Rat) / 55651810681984317578408404262652252221639871255129222257894210877027015625)
def q11EdgeS003G018082P03LogP4 : Rat := ((13013137399623535760917902065341041468211326592375165769087869395136265778351364421615228641 : Rat) / 212473969744256040258969847118225340127105308178195247670363791714450867656527329801957638500390625)
def q11EdgeS003G018082P03LogP5 : Rat := ((781587345404468969879175608987666361407738385924051286890967739804258704554858557677743712643797574179203803771449 : Rat) / 811207888218765447968623396670363053523432565047645318364411646117681698571531013487456715600517625451198786938223134765625)
def q11EdgeS003G018082P03LogP6 : Rat := ((46943235880540009617120752907099923602261391138070087806247494213602678013350018814501941736367598899312428850225406224861901155916612561 : Rat) / 3097124032183423794809098655744036864227411808471182538917220012228311408629022895648314408537629748270987038509073092660666955710448636093994140625)
theorem q11EdgeS003G018082P03LogH6_exact : hsum (q11EdgeS003G018082P03LogY ^ 2) 6 0 = q11EdgeS003G018082P03LogH6 := by
  have hBridge1 : q11EdgeS003G018082P03LogY = N3.frac (-245074289317) (1953948966235) := rfl
  have hInt2 : (1953948966235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1953948966235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3817916562650825170075225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-245074289317 : Int) * (-245074289317 : Int) * (3817916562650825170075225 : Int) = (60061407284232620326489 : Int) * 1953948966235 * 1953948966235 := rfl
  have hBridge6 : (q11EdgeS003G018082P03LogY * q11EdgeS003G018082P03LogY) = N3.frac (60061407284232620326489) (3817916562650825170075225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P03LogY ^ 2) = (q11EdgeS003G018082P03LogY * q11EdgeS003G018082P03LogY) := pow_two q11EdgeS003G018082P03LogY
  have hBridge8 : (q11EdgeS003G018082P03LogY ^ 2) = N3.frac (60061407284232620326489) (3817916562650825170075225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G018082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G018082P03LogH5_exact : hsum (q11EdgeS003G018082P03LogY ^ 2) 5 1 = q11EdgeS003G018082P03LogH5 := by
  have hBridge1 : q11EdgeS003G018082P03LogY = N3.frac (-245074289317) (1953948966235) := rfl
  have hInt2 : (1953948966235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1953948966235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3817916562650825170075225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-245074289317 : Int) * (-245074289317 : Int) * (3817916562650825170075225 : Int) = (60061407284232620326489 : Int) * 1953948966235 * 1953948966235 := rfl
  have hBridge6 : (q11EdgeS003G018082P03LogY * q11EdgeS003G018082P03LogY) = N3.frac (60061407284232620326489) (3817916562650825170075225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P03LogY ^ 2) = (q11EdgeS003G018082P03LogY * q11EdgeS003G018082P03LogY) := pow_two q11EdgeS003G018082P03LogY
  have hBridge8 : (q11EdgeS003G018082P03LogY ^ 2) = N3.frac (60061407284232620326489) (3817916562650825170075225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G018082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3817916562650825170075225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (60061407284232620326489 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3817916562650825170075225 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G018082P03LogY ^ 2) * q11EdgeS003G018082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G018082P03LogY ^ 2) * q11EdgeS003G018082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G018082P03LogY ^ 2) * q11EdgeS003G018082P03LogH6)) = q11EdgeS003G018082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G018082P03LogY ^ 2) 5 0 q11EdgeS003G018082P03LogH6 q11EdgeS003G018082P03LogH5 q11EdgeS003G018082P03LogH6_exact hBridge32
theorem q11EdgeS003G018082P03LogH4_exact : hsum (q11EdgeS003G018082P03LogY ^ 2) 4 2 = q11EdgeS003G018082P03LogH4 := by
  have hBridge1 : q11EdgeS003G018082P03LogY = N3.frac (-245074289317) (1953948966235) := rfl
  have hInt2 : (1953948966235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1953948966235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3817916562650825170075225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-245074289317 : Int) * (-245074289317 : Int) * (3817916562650825170075225 : Int) = (60061407284232620326489 : Int) * 1953948966235 * 1953948966235 := rfl
  have hBridge6 : (q11EdgeS003G018082P03LogY * q11EdgeS003G018082P03LogY) = N3.frac (60061407284232620326489) (3817916562650825170075225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P03LogY ^ 2) = (q11EdgeS003G018082P03LogY * q11EdgeS003G018082P03LogY) := pow_two q11EdgeS003G018082P03LogY
  have hBridge8 : (q11EdgeS003G018082P03LogY ^ 2) = N3.frac (60061407284232620326489) (3817916562650825170075225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082P03LogH4 = N3.frac (3867057714065197313978716) (34361249063857426530677025) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G018082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3817916562650825170075225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3817916562650825170075225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (60061407284232620326489 : Int) * (1 : Int) * (3817916562650825170075225 : Int) = (5460127934930238211499 : Int) * 3817916562650825170075225 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G018082P03LogY ^ 2) * q11EdgeS003G018082P03LogH5) = N3.frac (5460127934930238211499) (3817916562650825170075225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3817916562650825170075225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (34361249063857426530677025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3817916562650825170075225 + (5460127934930238211499 : Int) * 9) * (34361249063857426530677025 : Int) = (3867057714065197313978716 : Int) * 9 * 3817916562650825170075225 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G018082P03LogY ^ 2) * q11EdgeS003G018082P03LogH5)) = N3.frac (3867057714065197313978716) (34361249063857426530677025) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (34361249063857426530677025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34361249063857426530677025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3867057714065197313978716 : Int) * 34361249063857426530677025 = (3867057714065197313978716 : Int) * 34361249063857426530677025 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G018082P03LogY ^ 2) * q11EdgeS003G018082P03LogH5)) = q11EdgeS003G018082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G018082P03LogY ^ 2) 4 1 q11EdgeS003G018082P03LogH5 q11EdgeS003G018082P03LogH4 q11EdgeS003G018082P03LogH5_exact hBridge32
theorem q11EdgeS003G018082P03LogH3_exact : hsum (q11EdgeS003G018082P03LogY ^ 2) 3 3 = q11EdgeS003G018082P03LogH3 := by
  have hBridge1 : q11EdgeS003G018082P03LogY = N3.frac (-245074289317) (1953948966235) := rfl
  have hInt2 : (1953948966235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1953948966235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3817916562650825170075225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-245074289317 : Int) * (-245074289317 : Int) * (3817916562650825170075225 : Int) = (60061407284232620326489 : Int) * 1953948966235 * 1953948966235 := rfl
  have hBridge6 : (q11EdgeS003G018082P03LogY * q11EdgeS003G018082P03LogY) = N3.frac (60061407284232620326489) (3817916562650825170075225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P03LogY ^ 2) = (q11EdgeS003G018082P03LogY * q11EdgeS003G018082P03LogY) := pow_two q11EdgeS003G018082P03LogY
  have hBridge8 : (q11EdgeS003G018082P03LogY ^ 2) = N3.frac (60061407284232620326489) (3817916562650825170075225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082P03LogH3 = N3.frac (18973458344680593405168723320219564410400864037499) (131188381914271430124152190258807109921489429205625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G018082P03LogH4 = N3.frac (3867057714065197313978716) (34361249063857426530677025) := rfl
  have hInt19 : (3817916562650825170075225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (34361249063857426530677025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (131188381914271430124152190258807109921489429205625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (60061407284232620326489 : Int) * (3867057714065197313978716 : Int) * (131188381914271430124152190258807109921489429205625 : Int) = (232260928356103387432696140389977278759517008124 : Int) * 3817916562650825170075225 * 34361249063857426530677025 := rfl
  have hBridge23 : ((q11EdgeS003G018082P03LogY ^ 2) * q11EdgeS003G018082P03LogH4) = N3.frac (232260928356103387432696140389977278759517008124) (131188381914271430124152190258807109921489429205625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (131188381914271430124152190258807109921489429205625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (131188381914271430124152190258807109921489429205625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 131188381914271430124152190258807109921489429205625 + (232260928356103387432696140389977278759517008124 : Int) * 7) * (131188381914271430124152190258807109921489429205625 : Int) = (18973458344680593405168723320219564410400864037499 : Int) * 7 * 131188381914271430124152190258807109921489429205625 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G018082P03LogY ^ 2) * q11EdgeS003G018082P03LogH4)) = N3.frac (18973458344680593405168723320219564410400864037499) (131188381914271430124152190258807109921489429205625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (131188381914271430124152190258807109921489429205625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (131188381914271430124152190258807109921489429205625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (18973458344680593405168723320219564410400864037499 : Int) * 131188381914271430124152190258807109921489429205625 = (18973458344680593405168723320219564410400864037499 : Int) * 131188381914271430124152190258807109921489429205625 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G018082P03LogY ^ 2) * q11EdgeS003G018082P03LogH4)) = q11EdgeS003G018082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G018082P03LogY ^ 2) 3 2 q11EdgeS003G018082P03LogH4 q11EdgeS003G018082P03LogH3 q11EdgeS003G018082P03LogH4_exact hBridge32
theorem q11EdgeS003G018082P03LogH2_exact : hsum (q11EdgeS003G018082P03LogY ^ 2) 2 4 = q11EdgeS003G018082P03LogH2 := by
  have hBridge1 : q11EdgeS003G018082P03LogY = N3.frac (-245074289317) (1953948966235) := rfl
  have hInt2 : (1953948966235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1953948966235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3817916562650825170075225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-245074289317 : Int) * (-245074289317 : Int) * (3817916562650825170075225 : Int) = (60061407284232620326489 : Int) * 1953948966235 * 1953948966235 := rfl
  have hBridge6 : (q11EdgeS003G018082P03LogY * q11EdgeS003G018082P03LogY) = N3.frac (60061407284232620326489) (3817916562650825170075225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P03LogY ^ 2) = (q11EdgeS003G018082P03LogY * q11EdgeS003G018082P03LogY) := pow_two q11EdgeS003G018082P03LogY
  have hBridge8 : (q11EdgeS003G018082P03LogY ^ 2) = N3.frac (60061407284232620326489) (3817916562650825170075225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082P03LogH2 = N3.frac (101312831836802054828608535835982402617988806663062648965732066294767639136) (500866296137858858205675638363870269994758841296163000321047897893243140625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G018082P03LogH3 = N3.frac (18973458344680593405168723320219564410400864037499) (131188381914271430124152190258807109921489429205625) := rfl
  have hInt19 : (3817916562650825170075225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (131188381914271430124152190258807109921489429205625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (500866296137858858205675638363870269994758841296163000321047897893243140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (60061407284232620326489 : Int) * (18973458344680593405168723320219564410400864037499 : Int) * (500866296137858858205675638363870269994758841296163000321047897893243140625 : Int) = (1139572609230283187473408163208348619037038403830048901522486716119011011 : Int) * 3817916562650825170075225 * 131188381914271430124152190258807109921489429205625 := rfl
  have hBridge23 : ((q11EdgeS003G018082P03LogY ^ 2) * q11EdgeS003G018082P03LogH3) = N3.frac (1139572609230283187473408163208348619037038403830048901522486716119011011) (500866296137858858205675638363870269994758841296163000321047897893243140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (500866296137858858205675638363870269994758841296163000321047897893243140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (500866296137858858205675638363870269994758841296163000321047897893243140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 500866296137858858205675638363870269994758841296163000321047897893243140625 + (1139572609230283187473408163208348619037038403830048901522486716119011011 : Int) * 5) * (500866296137858858205675638363870269994758841296163000321047897893243140625 : Int) = (101312831836802054828608535835982402617988806663062648965732066294767639136 : Int) * 5 * 500866296137858858205675638363870269994758841296163000321047897893243140625 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G018082P03LogY ^ 2) * q11EdgeS003G018082P03LogH3)) = N3.frac (101312831836802054828608535835982402617988806663062648965732066294767639136) (500866296137858858205675638363870269994758841296163000321047897893243140625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (500866296137858858205675638363870269994758841296163000321047897893243140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (500866296137858858205675638363870269994758841296163000321047897893243140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (101312831836802054828608535835982402617988806663062648965732066294767639136 : Int) * 500866296137858858205675638363870269994758841296163000321047897893243140625 = (101312831836802054828608535835982402617988806663062648965732066294767639136 : Int) * 500866296137858858205675638363870269994758841296163000321047897893243140625 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G018082P03LogY ^ 2) * q11EdgeS003G018082P03LogH3)) = q11EdgeS003G018082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G018082P03LogY ^ 2) 2 3 q11EdgeS003G018082P03LogH3 q11EdgeS003G018082P03LogH2 q11EdgeS003G018082P03LogH3_exact hBridge32
theorem q11EdgeS003G018082P03LogH1_exact : hsum (q11EdgeS003G018082P03LogY ^ 2) 1 5 = q11EdgeS003G018082P03LogH1 := by
  have hBridge1 : q11EdgeS003G018082P03LogY = N3.frac (-245074289317) (1953948966235) := rfl
  have hInt2 : (1953948966235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1953948966235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3817916562650825170075225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-245074289317 : Int) * (-245074289317 : Int) * (3817916562650825170075225 : Int) = (60061407284232620326489 : Int) * 1953948966235 * 1953948966235 := rfl
  have hBridge6 : (q11EdgeS003G018082P03LogY * q11EdgeS003G018082P03LogY) = N3.frac (60061407284232620326489) (3817916562650825170075225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P03LogY ^ 2) = (q11EdgeS003G018082P03LogY * q11EdgeS003G018082P03LogY) := pow_two q11EdgeS003G018082P03LogY
  have hBridge8 : (q11EdgeS003G018082P03LogY ^ 2) = N3.frac (60061407284232620326489) (3817916562650825170075225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082P03LogH1 = N3.frac (643506900488837258236078099488079765883755556599580136933980639268320600733306808713225123555045379) (1912265727698304362330728624064028061143947773603757229033274125430057808908745968217618746503515625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G018082P03LogH2 = N3.frac (101312831836802054828608535835982402617988806663062648965732066294767639136) (500866296137858858205675638363870269994758841296163000321047897893243140625) := rfl
  have hInt19 : (3817916562650825170075225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (500866296137858858205675638363870269994758841296163000321047897893243140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1912265727698304362330728624064028061143947773603757229033274125430057808908745968217618746503515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (60061407284232620326489 : Int) * (101312831836802054828608535835982402617988806663062648965732066294767639136 : Int) * (1912265727698304362330728624064028061143947773603757229033274125430057808908745968217618746503515625 : Int) = (6084991256069137459168558133403745502439632064994393922889264124967997763724819307352208053873504 : Int) * 3817916562650825170075225 * 500866296137858858205675638363870269994758841296163000321047897893243140625 := rfl
  have hBridge23 : ((q11EdgeS003G018082P03LogY ^ 2) * q11EdgeS003G018082P03LogH2) = N3.frac (6084991256069137459168558133403745502439632064994393922889264124967997763724819307352208053873504) (1912265727698304362330728624064028061143947773603757229033274125430057808908745968217618746503515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1912265727698304362330728624064028061143947773603757229033274125430057808908745968217618746503515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1912265727698304362330728624064028061143947773603757229033274125430057808908745968217618746503515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1912265727698304362330728624064028061143947773603757229033274125430057808908745968217618746503515625 + (6084991256069137459168558133403745502439632064994393922889264124967997763724819307352208053873504 : Int) * 3) * (1912265727698304362330728624064028061143947773603757229033274125430057808908745968217618746503515625 : Int) = (643506900488837258236078099488079765883755556599580136933980639268320600733306808713225123555045379 : Int) * 3 * 1912265727698304362330728624064028061143947773603757229033274125430057808908745968217618746503515625 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G018082P03LogY ^ 2) * q11EdgeS003G018082P03LogH2)) = N3.frac (643506900488837258236078099488079765883755556599580136933980639268320600733306808713225123555045379) (1912265727698304362330728624064028061143947773603757229033274125430057808908745968217618746503515625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1912265727698304362330728624064028061143947773603757229033274125430057808908745968217618746503515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1912265727698304362330728624064028061143947773603757229033274125430057808908745968217618746503515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (643506900488837258236078099488079765883755556599580136933980639268320600733306808713225123555045379 : Int) * 1912265727698304362330728624064028061143947773603757229033274125430057808908745968217618746503515625 = (643506900488837258236078099488079765883755556599580136933980639268320600733306808713225123555045379 : Int) * 1912265727698304362330728624064028061143947773603757229033274125430057808908745968217618746503515625 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G018082P03LogY ^ 2) * q11EdgeS003G018082P03LogH2)) = q11EdgeS003G018082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G018082P03LogY ^ 2) 1 4 q11EdgeS003G018082P03LogH2 q11EdgeS003G018082P03LogH1 q11EdgeS003G018082P03LogH2_exact hBridge32
theorem q11EdgeS003G018082P03LogH0_exact : hsum (q11EdgeS003G018082P03LogY ^ 2) 0 6 = q11EdgeS003G018082P03LogH0 := by
  have hBridge1 : q11EdgeS003G018082P03LogY = N3.frac (-245074289317) (1953948966235) := rfl
  have hInt2 : (1953948966235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1953948966235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3817916562650825170075225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-245074289317 : Int) * (-245074289317 : Int) * (3817916562650825170075225 : Int) = (60061407284232620326489 : Int) * 1953948966235 * 1953948966235 := rfl
  have hBridge6 : (q11EdgeS003G018082P03LogY * q11EdgeS003G018082P03LogY) = N3.frac (60061407284232620326489) (3817916562650825170075225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P03LogY ^ 2) = (q11EdgeS003G018082P03LogY * q11EdgeS003G018082P03LogY) := pow_two q11EdgeS003G018082P03LogY
  have hBridge8 : (q11EdgeS003G018082P03LogY ^ 2) = N3.frac (60061407284232620326489) (3817916562650825170075225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082P03LogH0 = N3.frac (7339520924009363237765411177946164576524458515852136915888690779503694476406854812361583040950338908660223755100434403634956) (7300870993968889031717610570033267481710893085428807865279704815059135287143779121387110440404658629060789082444008212890625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G018082P03LogH1 = N3.frac (643506900488837258236078099488079765883755556599580136933980639268320600733306808713225123555045379) (1912265727698304362330728624064028061143947773603757229033274125430057808908745968217618746503515625) := rfl
  have hInt19 : (3817916562650825170075225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1912265727698304362330728624064028061143947773603757229033274125430057808908745968217618746503515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7300870993968889031717610570033267481710893085428807865279704815059135287143779121387110440404658629060789082444008212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (60061407284232620326489 : Int) * (643506900488837258236078099488079765883755556599580136933980639268320600733306808713225123555045379 : Int) * (7300870993968889031717610570033267481710893085428807865279704815059135287143779121387110440404658629060789082444008212890625 : Int) = (38649930040474206047800607912897094813565430423329050608985964444559189263075690974472600545680279599434672656426190744331 : Int) * 3817916562650825170075225 * 1912265727698304362330728624064028061143947773603757229033274125430057808908745968217618746503515625 := rfl
  have hBridge23 : ((q11EdgeS003G018082P03LogY ^ 2) * q11EdgeS003G018082P03LogH1) = N3.frac (38649930040474206047800607912897094813565430423329050608985964444559189263075690974472600545680279599434672656426190744331) (7300870993968889031717610570033267481710893085428807865279704815059135287143779121387110440404658629060789082444008212890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7300870993968889031717610570033267481710893085428807865279704815059135287143779121387110440404658629060789082444008212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7300870993968889031717610570033267481710893085428807865279704815059135287143779121387110440404658629060789082444008212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7300870993968889031717610570033267481710893085428807865279704815059135287143779121387110440404658629060789082444008212890625 + (38649930040474206047800607912897094813565430423329050608985964444559189263075690974472600545680279599434672656426190744331 : Int) * 1) * (7300870993968889031717610570033267481710893085428807865279704815059135287143779121387110440404658629060789082444008212890625 : Int) = (7339520924009363237765411177946164576524458515852136915888690779503694476406854812361583040950338908660223755100434403634956 : Int) * 1 * 7300870993968889031717610570033267481710893085428807865279704815059135287143779121387110440404658629060789082444008212890625 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G018082P03LogY ^ 2) * q11EdgeS003G018082P03LogH1)) = N3.frac (7339520924009363237765411177946164576524458515852136915888690779503694476406854812361583040950338908660223755100434403634956) (7300870993968889031717610570033267481710893085428807865279704815059135287143779121387110440404658629060789082444008212890625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7300870993968889031717610570033267481710893085428807865279704815059135287143779121387110440404658629060789082444008212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7300870993968889031717610570033267481710893085428807865279704815059135287143779121387110440404658629060789082444008212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7339520924009363237765411177946164576524458515852136915888690779503694476406854812361583040950338908660223755100434403634956 : Int) * 7300870993968889031717610570033267481710893085428807865279704815059135287143779121387110440404658629060789082444008212890625 = (7339520924009363237765411177946164576524458515852136915888690779503694476406854812361583040950338908660223755100434403634956 : Int) * 7300870993968889031717610570033267481710893085428807865279704815059135287143779121387110440404658629060789082444008212890625 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G018082P03LogY ^ 2) * q11EdgeS003G018082P03LogH1)) = q11EdgeS003G018082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G018082P03LogY ^ 2) 0 5 q11EdgeS003G018082P03LogH1 q11EdgeS003G018082P03LogH0 q11EdgeS003G018082P03LogH1_exact hBridge32
theorem q11EdgeS003G018082P03LogP0_exact : (q11EdgeS003G018082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G018082P03LogP0 := by
  have hBridge1 : q11EdgeS003G018082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G018082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G018082P03LogP1_exact : (q11EdgeS003G018082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G018082P03LogP1 := by
  have hBridge1 : q11EdgeS003G018082P03LogP1 = N3.frac (60061407284232620326489) (3817916562650825170075225) := rfl
  have hBridge2 : q11EdgeS003G018082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G018082P03LogY = N3.frac (-245074289317) (1953948966235) := rfl
  have hInt4 : (1953948966235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1953948966235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3817916562650825170075225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-245074289317 : Int) * (-245074289317 : Int) * (3817916562650825170075225 : Int) = (60061407284232620326489 : Int) * 1953948966235 * 1953948966235 := rfl
  have hBridge8 : (q11EdgeS003G018082P03LogY * q11EdgeS003G018082P03LogY) = N3.frac (60061407284232620326489) (3817916562650825170075225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082P03LogY ^ 2) = (q11EdgeS003G018082P03LogY * q11EdgeS003G018082P03LogY) := pow_two q11EdgeS003G018082P03LogY
  have hBridge10 : (q11EdgeS003G018082P03LogY ^ 2) = N3.frac (60061407284232620326489) (3817916562650825170075225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3817916562650825170075225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3817916562650825170075225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (60061407284232620326489 : Int) * (3817916562650825170075225 : Int) = (60061407284232620326489 : Int) * 1 * 3817916562650825170075225 := rfl
  have hBridge15 : (q11EdgeS003G018082P03LogP0 * (q11EdgeS003G018082P03LogY ^ 2)) = N3.frac (60061407284232620326489) (3817916562650825170075225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3817916562650825170075225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3817916562650825170075225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (60061407284232620326489 : Int) * 3817916562650825170075225 = (60061407284232620326489 : Int) * 3817916562650825170075225 := rfl
  have hBridge19 : (q11EdgeS003G018082P03LogP0 * (q11EdgeS003G018082P03LogY ^ 2)) = q11EdgeS003G018082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082P03LogY ^ 2) 0 q11EdgeS003G018082P03LogP0 q11EdgeS003G018082P03LogP1 q11EdgeS003G018082P03LogP0_exact hBridge19
theorem q11EdgeS003G018082P03LogP2_exact : (q11EdgeS003G018082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G018082P03LogP2 := by
  have hBridge1 : q11EdgeS003G018082P03LogP2 = N3.frac (3607372644962471264999639877708047848955067121) (14576486879363492236016910028756345546832158800625) := rfl
  have hBridge2 : q11EdgeS003G018082P03LogP1 = N3.frac (60061407284232620326489) (3817916562650825170075225) := rfl
  have hBridge3 : q11EdgeS003G018082P03LogY = N3.frac (-245074289317) (1953948966235) := rfl
  have hInt4 : (1953948966235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1953948966235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3817916562650825170075225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-245074289317 : Int) * (-245074289317 : Int) * (3817916562650825170075225 : Int) = (60061407284232620326489 : Int) * 1953948966235 * 1953948966235 := rfl
  have hBridge8 : (q11EdgeS003G018082P03LogY * q11EdgeS003G018082P03LogY) = N3.frac (60061407284232620326489) (3817916562650825170075225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082P03LogY ^ 2) = (q11EdgeS003G018082P03LogY * q11EdgeS003G018082P03LogY) := pow_two q11EdgeS003G018082P03LogY
  have hBridge10 : (q11EdgeS003G018082P03LogY ^ 2) = N3.frac (60061407284232620326489) (3817916562650825170075225) := hBridge9.trans hBridge8
  have hInt11 : (3817916562650825170075225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3817916562650825170075225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14576486879363492236016910028756345546832158800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (60061407284232620326489 : Int) * (60061407284232620326489 : Int) * (14576486879363492236016910028756345546832158800625 : Int) = (3607372644962471264999639877708047848955067121 : Int) * 3817916562650825170075225 * 3817916562650825170075225 := rfl
  have hBridge15 : (q11EdgeS003G018082P03LogP1 * (q11EdgeS003G018082P03LogY ^ 2)) = N3.frac (3607372644962471264999639877708047848955067121) (14576486879363492236016910028756345546832158800625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14576486879363492236016910028756345546832158800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14576486879363492236016910028756345546832158800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3607372644962471264999639877708047848955067121 : Int) * 14576486879363492236016910028756345546832158800625 = (3607372644962471264999639877708047848955067121 : Int) * 14576486879363492236016910028756345546832158800625 := rfl
  have hBridge19 : (q11EdgeS003G018082P03LogP1 * (q11EdgeS003G018082P03LogY ^ 2)) = q11EdgeS003G018082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082P03LogY ^ 2) 1 q11EdgeS003G018082P03LogP1 q11EdgeS003G018082P03LogP2 q11EdgeS003G018082P03LogP1_exact hBridge19
theorem q11EdgeS003G018082P03LogP3_exact : (q11EdgeS003G018082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G018082P03LogP3 := by
  have hBridge1 : q11EdgeS003G018082P03LogP3 = N3.frac (216663877655090465744728722355167511367470270293585071235177929268169) (55651810681984317578408404262652252221639871255129222257894210877027015625) := rfl
  have hBridge2 : q11EdgeS003G018082P03LogP2 = N3.frac (3607372644962471264999639877708047848955067121) (14576486879363492236016910028756345546832158800625) := rfl
  have hBridge3 : q11EdgeS003G018082P03LogY = N3.frac (-245074289317) (1953948966235) := rfl
  have hInt4 : (1953948966235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1953948966235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3817916562650825170075225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-245074289317 : Int) * (-245074289317 : Int) * (3817916562650825170075225 : Int) = (60061407284232620326489 : Int) * 1953948966235 * 1953948966235 := rfl
  have hBridge8 : (q11EdgeS003G018082P03LogY * q11EdgeS003G018082P03LogY) = N3.frac (60061407284232620326489) (3817916562650825170075225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082P03LogY ^ 2) = (q11EdgeS003G018082P03LogY * q11EdgeS003G018082P03LogY) := pow_two q11EdgeS003G018082P03LogY
  have hBridge10 : (q11EdgeS003G018082P03LogY ^ 2) = N3.frac (60061407284232620326489) (3817916562650825170075225) := hBridge9.trans hBridge8
  have hInt11 : (14576486879363492236016910028756345546832158800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3817916562650825170075225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (55651810681984317578408404262652252221639871255129222257894210877027015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3607372644962471264999639877708047848955067121 : Int) * (60061407284232620326489 : Int) * (55651810681984317578408404262652252221639871255129222257894210877027015625 : Int) = (216663877655090465744728722355167511367470270293585071235177929268169 : Int) * 14576486879363492236016910028756345546832158800625 * 3817916562650825170075225 := rfl
  have hBridge15 : (q11EdgeS003G018082P03LogP2 * (q11EdgeS003G018082P03LogY ^ 2)) = N3.frac (216663877655090465744728722355167511367470270293585071235177929268169) (55651810681984317578408404262652252221639871255129222257894210877027015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (55651810681984317578408404262652252221639871255129222257894210877027015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (55651810681984317578408404262652252221639871255129222257894210877027015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (216663877655090465744728722355167511367470270293585071235177929268169 : Int) * 55651810681984317578408404262652252221639871255129222257894210877027015625 = (216663877655090465744728722355167511367470270293585071235177929268169 : Int) * 55651810681984317578408404262652252221639871255129222257894210877027015625 := rfl
  have hBridge19 : (q11EdgeS003G018082P03LogP2 * (q11EdgeS003G018082P03LogY ^ 2)) = q11EdgeS003G018082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082P03LogY ^ 2) 2 q11EdgeS003G018082P03LogP2 q11EdgeS003G018082P03LogP3 q11EdgeS003G018082P03LogP2_exact hBridge19
theorem q11EdgeS003G018082P03LogP4_exact : (q11EdgeS003G018082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G018082P03LogP4 := by
  have hBridge1 : q11EdgeS003G018082P03LogP4 = N3.frac (13013137399623535760917902065341041468211326592375165769087869395136265778351364421615228641) (212473969744256040258969847118225340127105308178195247670363791714450867656527329801957638500390625) := rfl
  have hBridge2 : q11EdgeS003G018082P03LogP3 = N3.frac (216663877655090465744728722355167511367470270293585071235177929268169) (55651810681984317578408404262652252221639871255129222257894210877027015625) := rfl
  have hBridge3 : q11EdgeS003G018082P03LogY = N3.frac (-245074289317) (1953948966235) := rfl
  have hInt4 : (1953948966235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1953948966235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3817916562650825170075225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-245074289317 : Int) * (-245074289317 : Int) * (3817916562650825170075225 : Int) = (60061407284232620326489 : Int) * 1953948966235 * 1953948966235 := rfl
  have hBridge8 : (q11EdgeS003G018082P03LogY * q11EdgeS003G018082P03LogY) = N3.frac (60061407284232620326489) (3817916562650825170075225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082P03LogY ^ 2) = (q11EdgeS003G018082P03LogY * q11EdgeS003G018082P03LogY) := pow_two q11EdgeS003G018082P03LogY
  have hBridge10 : (q11EdgeS003G018082P03LogY ^ 2) = N3.frac (60061407284232620326489) (3817916562650825170075225) := hBridge9.trans hBridge8
  have hInt11 : (55651810681984317578408404262652252221639871255129222257894210877027015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3817916562650825170075225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (212473969744256040258969847118225340127105308178195247670363791714450867656527329801957638500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (216663877655090465744728722355167511367470270293585071235177929268169 : Int) * (60061407284232620326489 : Int) * (212473969744256040258969847118225340127105308178195247670363791714450867656527329801957638500390625 : Int) = (13013137399623535760917902065341041468211326592375165769087869395136265778351364421615228641 : Int) * 55651810681984317578408404262652252221639871255129222257894210877027015625 * 3817916562650825170075225 := rfl
  have hBridge15 : (q11EdgeS003G018082P03LogP3 * (q11EdgeS003G018082P03LogY ^ 2)) = N3.frac (13013137399623535760917902065341041468211326592375165769087869395136265778351364421615228641) (212473969744256040258969847118225340127105308178195247670363791714450867656527329801957638500390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (212473969744256040258969847118225340127105308178195247670363791714450867656527329801957638500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (212473969744256040258969847118225340127105308178195247670363791714450867656527329801957638500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13013137399623535760917902065341041468211326592375165769087869395136265778351364421615228641 : Int) * 212473969744256040258969847118225340127105308178195247670363791714450867656527329801957638500390625 = (13013137399623535760917902065341041468211326592375165769087869395136265778351364421615228641 : Int) * 212473969744256040258969847118225340127105308178195247670363791714450867656527329801957638500390625 := rfl
  have hBridge19 : (q11EdgeS003G018082P03LogP3 * (q11EdgeS003G018082P03LogY ^ 2)) = q11EdgeS003G018082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082P03LogY ^ 2) 3 q11EdgeS003G018082P03LogP3 q11EdgeS003G018082P03LogP4 q11EdgeS003G018082P03LogP3_exact hBridge19
theorem q11EdgeS003G018082P03LogP5_exact : (q11EdgeS003G018082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G018082P03LogP5 := by
  have hBridge1 : q11EdgeS003G018082P03LogP5 = N3.frac (781587345404468969879175608987666361407738385924051286890967739804258704554858557677743712643797574179203803771449) (811207888218765447968623396670363053523432565047645318364411646117681698571531013487456715600517625451198786938223134765625) := rfl
  have hBridge2 : q11EdgeS003G018082P03LogP4 = N3.frac (13013137399623535760917902065341041468211326592375165769087869395136265778351364421615228641) (212473969744256040258969847118225340127105308178195247670363791714450867656527329801957638500390625) := rfl
  have hBridge3 : q11EdgeS003G018082P03LogY = N3.frac (-245074289317) (1953948966235) := rfl
  have hInt4 : (1953948966235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1953948966235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3817916562650825170075225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-245074289317 : Int) * (-245074289317 : Int) * (3817916562650825170075225 : Int) = (60061407284232620326489 : Int) * 1953948966235 * 1953948966235 := rfl
  have hBridge8 : (q11EdgeS003G018082P03LogY * q11EdgeS003G018082P03LogY) = N3.frac (60061407284232620326489) (3817916562650825170075225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082P03LogY ^ 2) = (q11EdgeS003G018082P03LogY * q11EdgeS003G018082P03LogY) := pow_two q11EdgeS003G018082P03LogY
  have hBridge10 : (q11EdgeS003G018082P03LogY ^ 2) = N3.frac (60061407284232620326489) (3817916562650825170075225) := hBridge9.trans hBridge8
  have hInt11 : (212473969744256040258969847118225340127105308178195247670363791714450867656527329801957638500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3817916562650825170075225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (811207888218765447968623396670363053523432565047645318364411646117681698571531013487456715600517625451198786938223134765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13013137399623535760917902065341041468211326592375165769087869395136265778351364421615228641 : Int) * (60061407284232620326489 : Int) * (811207888218765447968623396670363053523432565047645318364411646117681698571531013487456715600517625451198786938223134765625 : Int) = (781587345404468969879175608987666361407738385924051286890967739804258704554858557677743712643797574179203803771449 : Int) * 212473969744256040258969847118225340127105308178195247670363791714450867656527329801957638500390625 * 3817916562650825170075225 := rfl
  have hBridge15 : (q11EdgeS003G018082P03LogP4 * (q11EdgeS003G018082P03LogY ^ 2)) = N3.frac (781587345404468969879175608987666361407738385924051286890967739804258704554858557677743712643797574179203803771449) (811207888218765447968623396670363053523432565047645318364411646117681698571531013487456715600517625451198786938223134765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (811207888218765447968623396670363053523432565047645318364411646117681698571531013487456715600517625451198786938223134765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (811207888218765447968623396670363053523432565047645318364411646117681698571531013487456715600517625451198786938223134765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (781587345404468969879175608987666361407738385924051286890967739804258704554858557677743712643797574179203803771449 : Int) * 811207888218765447968623396670363053523432565047645318364411646117681698571531013487456715600517625451198786938223134765625 = (781587345404468969879175608987666361407738385924051286890967739804258704554858557677743712643797574179203803771449 : Int) * 811207888218765447968623396670363053523432565047645318364411646117681698571531013487456715600517625451198786938223134765625 := rfl
  have hBridge19 : (q11EdgeS003G018082P03LogP4 * (q11EdgeS003G018082P03LogY ^ 2)) = q11EdgeS003G018082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082P03LogY ^ 2) 4 q11EdgeS003G018082P03LogP4 q11EdgeS003G018082P03LogP5 q11EdgeS003G018082P03LogP4_exact hBridge19
theorem q11EdgeS003G018082P03LogP6_exact : (q11EdgeS003G018082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G018082P03LogP6 := by
  have hBridge1 : q11EdgeS003G018082P03LogP6 = N3.frac (46943235880540009617120752907099923602261391138070087806247494213602678013350018814501941736367598899312428850225406224861901155916612561) (3097124032183423794809098655744036864227411808471182538917220012228311408629022895648314408537629748270987038509073092660666955710448636093994140625) := rfl
  have hBridge2 : q11EdgeS003G018082P03LogP5 = N3.frac (781587345404468969879175608987666361407738385924051286890967739804258704554858557677743712643797574179203803771449) (811207888218765447968623396670363053523432565047645318364411646117681698571531013487456715600517625451198786938223134765625) := rfl
  have hBridge3 : q11EdgeS003G018082P03LogY = N3.frac (-245074289317) (1953948966235) := rfl
  have hInt4 : (1953948966235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1953948966235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3817916562650825170075225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-245074289317 : Int) * (-245074289317 : Int) * (3817916562650825170075225 : Int) = (60061407284232620326489 : Int) * 1953948966235 * 1953948966235 := rfl
  have hBridge8 : (q11EdgeS003G018082P03LogY * q11EdgeS003G018082P03LogY) = N3.frac (60061407284232620326489) (3817916562650825170075225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082P03LogY ^ 2) = (q11EdgeS003G018082P03LogY * q11EdgeS003G018082P03LogY) := pow_two q11EdgeS003G018082P03LogY
  have hBridge10 : (q11EdgeS003G018082P03LogY ^ 2) = N3.frac (60061407284232620326489) (3817916562650825170075225) := hBridge9.trans hBridge8
  have hInt11 : (811207888218765447968623396670363053523432565047645318364411646117681698571531013487456715600517625451198786938223134765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3817916562650825170075225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3097124032183423794809098655744036864227411808471182538917220012228311408629022895648314408537629748270987038509073092660666955710448636093994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (781587345404468969879175608987666361407738385924051286890967739804258704554858557677743712643797574179203803771449 : Int) * (60061407284232620326489 : Int) * (3097124032183423794809098655744036864227411808471182538917220012228311408629022895648314408537629748270987038509073092660666955710448636093994140625 : Int) = (46943235880540009617120752907099923602261391138070087806247494213602678013350018814501941736367598899312428850225406224861901155916612561 : Int) * 811207888218765447968623396670363053523432565047645318364411646117681698571531013487456715600517625451198786938223134765625 * 3817916562650825170075225 := rfl
  have hBridge15 : (q11EdgeS003G018082P03LogP5 * (q11EdgeS003G018082P03LogY ^ 2)) = N3.frac (46943235880540009617120752907099923602261391138070087806247494213602678013350018814501941736367598899312428850225406224861901155916612561) (3097124032183423794809098655744036864227411808471182538917220012228311408629022895648314408537629748270987038509073092660666955710448636093994140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3097124032183423794809098655744036864227411808471182538917220012228311408629022895648314408537629748270987038509073092660666955710448636093994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3097124032183423794809098655744036864227411808471182538917220012228311408629022895648314408537629748270987038509073092660666955710448636093994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (46943235880540009617120752907099923602261391138070087806247494213602678013350018814501941736367598899312428850225406224861901155916612561 : Int) * 3097124032183423794809098655744036864227411808471182538917220012228311408629022895648314408537629748270987038509073092660666955710448636093994140625 = (46943235880540009617120752907099923602261391138070087806247494213602678013350018814501941736367598899312428850225406224861901155916612561 : Int) * 3097124032183423794809098655744036864227411808471182538917220012228311408629022895648314408537629748270987038509073092660666955710448636093994140625 := rfl
  have hBridge19 : (q11EdgeS003G018082P03LogP5 * (q11EdgeS003G018082P03LogY ^ 2)) = q11EdgeS003G018082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082P03LogY ^ 2) 5 q11EdgeS003G018082P03LogP5 q11EdgeS003G018082P03LogP6 q11EdgeS003G018082P03LogP5_exact hBridge19
def q11EdgeS003G018082P03LogPositive : QI := ⟨((1246973887901 : Rat) / 1099511627776), ((155871735989 : Rat) / 137438953472)⟩
theorem q11EdgeS003G018082P03LogPositive_exact : logPos q11EdgeS003G018082P03LogArgument q11EdgeS003G018082P03LogK = q11EdgeS003G018082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G018082P03LogArgument q11EdgeS003G018082P03LogK q11EdgeS003G018082P03LogDown q11EdgeS003G018082P03LogUp q11EdgeS003G018082P03LogY q11EdgeS003G018082P03LogH0 q11EdgeS003G018082P03LogP6 q11EdgeS003G018082P03LogPositive
    q11EdgeS003G018082P03LogDown_exact q11EdgeS003G018082P03LogUp_exact q11EdgeS003G018082P03LogY_exact q11EdgeS003G018082P03LogH0_exact q11EdgeS003G018082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G018082P03LogDown = N3.frac (854437338459) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G018082P03LogUp = N3.frac (213609334615) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G018082P03LogY = N3.frac (-245074289317) (1953948966235) := rfl
  have hBridge7 : q11EdgeS003G018082P03LogH0 = N3.frac (7339520924009363237765411177946164576524458515852136915888690779503694476406854812361583040950338908660223755100434403634956) (7300870993968889031717610570033267481710893085428807865279704815059135287143779121387110440404658629060789082444008212890625) := rfl
  have hBridge8 : q11EdgeS003G018082P03LogP6 = N3.frac (46943235880540009617120752907099923602261391138070087806247494213602678013350018814501941736367598899312428850225406224861901155916612561) (3097124032183423794809098655744036864227411808471182538917220012228311408629022895648314408537629748270987038509073092660666955710448636093994140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (854437338459 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 854437338458 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G018082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1953948966235 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1953948966234 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-245074289317 : Int) * 1 < (0 : Int) * 1953948966235 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 245074289316 rfl
  have hBridge16 : q11EdgeS003G018082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G018082P03LogY) = N3.frac (245074289317) (1953948966235) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-245074289317) (1953948966235))
  have hInt18 : (1953948966235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (7300870993968889031717610570033267481710893085428807865279704815059135287143779121387110440404658629060789082444008212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14265529331280607643276055299760812065448241313412228670051716372510749254707597100045521024282458303331401156614844034847486519873046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-245074289317 : Int) * (7339520924009363237765411177946164576524458515852136915888690779503694476406854812361583040950338908660223755100434403634956 : Int) * (14265529331280607643276055299760812065448241313412228670051716372510749254707597100045521024282458303331401156614844034847486519873046875 : Int) = (-1798727874378845857749064239599444107277651932640711033317201098264438673781308366886716350193984016330197713407440015428813563198565052 : Int) * 1953948966235 * 7300870993968889031717610570033267481710893085428807865279704815059135287143779121387110440404658629060789082444008212890625 := rfl
  have hBridge22 : (q11EdgeS003G018082P03LogY * q11EdgeS003G018082P03LogH0) = N3.frac (-1798727874378845857749064239599444107277651932640711033317201098264438673781308366886716350193984016330197713407440015428813563198565052) (14265529331280607643276055299760812065448241313412228670051716372510749254707597100045521024282458303331401156614844034847486519873046875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (14265529331280607643276055299760812065448241313412228670051716372510749254707597100045521024282458303331401156614844034847486519873046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14265529331280607643276055299760812065448241313412228670051716372510749254707597100045521024282458303331401156614844034847486519873046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1798727874378845857749064239599444107277651932640711033317201098264438673781308366886716350193984016330197713407440015428813563198565052 : Int) * (14265529331280607643276055299760812065448241313412228670051716372510749254707597100045521024282458303331401156614844034847486519873046875 : Int) = (-3597455748757691715498128479198888214555303865281422066634402196528877347562616733773432700387968032660395426814880030857627126397130104 : Int) * 1 * 14265529331280607643276055299760812065448241313412228670051716372510749254707597100045521024282458303331401156614844034847486519873046875 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G018082P03LogY * q11EdgeS003G018082P03LogH0)) = N3.frac (-3597455748757691715498128479198888214555303865281422066634402196528877347562616733773432700387968032660395426814880030857627126397130104) (14265529331280607643276055299760812065448241313412228670051716372510749254707597100045521024282458303331401156614844034847486519873046875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1953948966235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3097124032183423794809098655744036864227411808471182538917220012228311408629022895648314408537629748270987038509073092660666955710448636093994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6051622300986375793770139077563188975622882355111898937705284699133563135690335945570170218682357104731278402537887505072364563756055642483925559366365966796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (245074289317 : Int) * (46943235880540009617120752907099923602261391138070087806247494213602678013350018814501941736367598899312428850225406224861901155916612561 : Int) * (6051622300986375793770139077563188975622882355111898937705284699133563135690335945570170218682357104731278402537887505072364563756055642483925559366365966796875 : Int) = (11504580171663637567100213794479475500329205007230288592051892237010746108329737299332642224356830273314704940414118865815658322255764633101110310837 : Int) * 1953948966235 * 3097124032183423794809098655744036864227411808471182538917220012228311408629022895648314408537629748270987038509073092660666955710448636093994140625 := rfl
  have hBridge32 : ((-q11EdgeS003G018082P03LogY) * q11EdgeS003G018082P03LogP6) = N3.frac (11504580171663637567100213794479475500329205007230288592051892237010746108329737299332642224356830273314704940414118865815658322255764633101110310837) (6051622300986375793770139077563188975622882355111898937705284699133563135690335945570170218682357104731278402537887505072364563756055642483925559366365966796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1953948966235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1953948966235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3817916562650825170075225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-245074289317 : Int) * (-245074289317 : Int) * (3817916562650825170075225 : Int) = (60061407284232620326489 : Int) * 1953948966235 * 1953948966235 := rfl
  have hBridge37 : (q11EdgeS003G018082P03LogY * q11EdgeS003G018082P03LogY) = N3.frac (60061407284232620326489) (3817916562650825170075225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G018082P03LogY ^ 2) = (q11EdgeS003G018082P03LogY * q11EdgeS003G018082P03LogY) := pow_two q11EdgeS003G018082P03LogY
  have hBridge39 : (q11EdgeS003G018082P03LogY ^ 2) = N3.frac (60061407284232620326489) (3817916562650825170075225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3817916562650825170075225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3817916562650825170075225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3817916562650825170075225 - (60061407284232620326489 : Int) * 1) * (3817916562650825170075225 : Int) = (3757855155366592549748736 : Int) * 1 * 3817916562650825170075225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G018082P03LogY ^ 2)) = N3.frac (3757855155366592549748736) (3817916562650825170075225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (6051622300986375793770139077563188975622882355111898937705284699133563135690335945570170218682357104731278402537887505072364563756055642483925559366365966796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3817916562650825170075225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5956421437954018994987429361763822972725676303510494571230998632333508499115438087682269837811573233541215558311075360868972302207699546401595300249600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3757855155366592549748736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (11504580171663637567100213794479475500329205007230288592051892237010746108329737299332642224356830273314704940414118865815658322255764633101110310837 : Int) * 3817916562650825170075225 * (5956421437954018994987429361763822972725676303510494571230998632333508499115438087682269837811573233541215558311075360868972302207699546401595300249600000000000 : Int) = (11504580171663637567100213794479475500329205007230288592051892237010746108329737299332642224356830273314704940414118865815658322255764633101110310837 : Int) * 6051622300986375793770139077563188975622882355111898937705284699133563135690335945570170218682357104731278402537887505072364563756055642483925559366365966796875 * (3757855155366592549748736 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G018082P03LogY) * q11EdgeS003G018082P03LogP6) / ((1 : Rat) - (q11EdgeS003G018082P03LogY ^ 2))) = N3.frac (11504580171663637567100213794479475500329205007230288592051892237010746108329737299332642224356830273314704940414118865815658322255764633101110310837) (5956421437954018994987429361763822972725676303510494571230998632333508499115438087682269837811573233541215558311075360868972302207699546401595300249600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (5956421437954018994987429361763822972725676303510494571230998632333508499115438087682269837811573233541215558311075360868972302207699546401595300249600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2978210718977009497493714680881911486362838151755247285615499316166754249557719043841134918905786616770607779155537680434486151103849773200797650124800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (11504580171663637567100213794479475500329205007230288592051892237010746108329737299332642224356830273314704940414118865815658322255764633101110310837 : Int) * (2978210718977009497493714680881911486362838151755247285615499316166754249557719043841134918905786616770607779155537680434486151103849773200797650124800000000000 : Int) = (11504580171663637567100213794479475500329205007230288592051892237010746108329737299332642224356830273314704940414118865815658322255764633101110310837 : Int) * 1 * 5956421437954018994987429361763822972725676303510494571230998632333508499115438087682269837811573233541215558311075360868972302207699546401595300249600000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G018082P03LogY) * q11EdgeS003G018082P03LogP6) / ((1 : Rat) - (q11EdgeS003G018082P03LogY ^ 2)))) = N3.frac (11504580171663637567100213794479475500329205007230288592051892237010746108329737299332642224356830273314704940414118865815658322255764633101110310837) (2978210718977009497493714680881911486362838151755247285615499316166754249557719043841134918905786616770607779155537680434486151103849773200797650124800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS003G018082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G018082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G018082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G018082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((213609334615 : Int) * 1099511627776 - (854437338459 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G018082P03LogUp - q11EdgeS003G018082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (854437338459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (854437338459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (854437338459 : Int) = (1 : Int) * 1099511627776 * (854437338459 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G018082P03LogUp - q11EdgeS003G018082P03LogDown) / q11EdgeS003G018082P03LogDown) = N3.frac (1) (854437338459) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (14265529331280607643276055299760812065448241313412228670051716372510749254707597100045521024282458303331401156614844034847486519873046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2978210718977009497493714680881911486362838151755247285615499316166754249557719043841134918905786616770607779155537680434486151103849773200797650124800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (595642143795401899498742936176382297272567630351049457123099863233350849911543808768226983781157323354121555831107536086897230220769954640159530024960000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-3597455748757691715498128479198888214555303865281422066634402196528877347562616733773432700387968032660395426814880030857627126397130104 : Int) * 2978210718977009497493714680881911486362838151755247285615499316166754249557719043841134918905786616770607779155537680434486151103849773200797650124800000000000 - (11504580171663637567100213794479475500329205007230288592051892237010746108329737299332642224356830273314704940414118865815658322255764633101110310837 : Int) * 14265529331280607643276055299760812065448241313412228670051716372510749254707597100045521024282458303331401156614844034847486519873046875) * (595642143795401899498742936176382297272567630351049457123099863233350849911543808768226983781157323354121555831107536086897230220769954640159530024960000000000 : Int) = (-150207973687548439751341237682890410931669398392072107117992623353933367688526614113569734020390935738225129558839578748426343994632622082937503317954407634929 : Int) * 14265529331280607643276055299760812065448241313412228670051716372510749254707597100045521024282458303331401156614844034847486519873046875 * 2978210718977009497493714680881911486362838151755247285615499316166754249557719043841134918905786616770607779155537680434486151103849773200797650124800000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G018082P03LogY * q11EdgeS003G018082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G018082P03LogY) * q11EdgeS003G018082P03LogP6) / ((1 : Rat) - (q11EdgeS003G018082P03LogY ^ 2))))) = N3.frac (-150207973687548439751341237682890410931669398392072107117992623353933367688526614113569734020390935738225129558839578748426343994632622082937503317954407634929) (595642143795401899498742936176382297272567630351049457123099863233350849911543808768226983781157323354121555831107536086897230220769954640159530024960000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G018082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (595642143795401899498742936176382297272567630351049457123099863233350849911543808768226983781157323354121555831107536086897230220769954640159530024960000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (29084089052509858373962057430487416859012091325734836773588860509440959468337100037511083192439322429400466593315797660493028819373532941414039552000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-150207973687548439751341237682890410931669398392072107117992623353933367688526614113569734020390935738225129558839578748426343994632622082937503317954407634929 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 595642143795401899498742936176382297272567630351049457123099863233350849911543808768226983781157323354121555831107536086897230220769954640159530024960000000000) * (29084089052509858373962057430487416859012091325734836773588860509440959468337100037511083192439322429400466593315797660493028819373532941414039552000000000000000000000 : Int) = (32984734936590832835727342213947980184608858737797406704041810545027360087784722379376002488134277736520870220898834998363948043749933927884282890518587180605764544243 : Int) * 595642143795401899498742936176382297272567630351049457123099863233350849911543808768226983781157323354121555831107536086897230220769954640159530024960000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G018082P03LogY * q11EdgeS003G018082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G018082P03LogY) * q11EdgeS003G018082P03LogP6) / ((1 : Rat) - (q11EdgeS003G018082P03LogY ^ 2))))) + ((q11EdgeS003G018082P03LogK : Rat) * L2.lo)) = N3.frac (32984734936590832835727342213947980184608858737797406704041810545027360087784722379376002488134277736520870220898834998363948043749933927884282890518587180605764544243) (29084089052509858373962057430487416859012091325734836773588860509440959468337100037511083192439322429400466593315797660493028819373532941414039552000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (14265529331280607643276055299760812065448241313412228670051716372510749254707597100045521024282458303331401156614844034847486519873046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2978210718977009497493714680881911486362838151755247285615499316166754249557719043841134918905786616770607779155537680434486151103849773200797650124800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (992736906325669832497904893627303828787612717251749095205166438722251416519239681280378306301928872256869259718512560144828717034616591066932550041600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-3597455748757691715498128479198888214555303865281422066634402196528877347562616733773432700387968032660395426814880030857627126397130104 : Int) * 2978210718977009497493714680881911486362838151755247285615499316166754249557719043841134918905786616770607779155537680434486151103849773200797650124800000000000 + (11504580171663637567100213794479475500329205007230288592051892237010746108329737299332642224356830273314704940414118865815658322255764633101110310837 : Int) * 14265529331280607643276055299760812065448241313412228670051716372510749254707597100045521024282458303331401156614844034847486519873046875) * (992736906325669832497904893627303828787612717251749095205166438722251416519239681280378306301928872256869259718512560144828717034616591066932550041600000000000 : Int) = (-250346622804911012804459637760083875689796013653234041858500846528521017989537192783729731834429798080803995749189494620434494080510597923391995774523272517657 : Int) * 14265529331280607643276055299760812065448241313412228670051716372510749254707597100045521024282458303331401156614844034847486519873046875 * 2978210718977009497493714680881911486362838151755247285615499316166754249557719043841134918905786616770607779155537680434486151103849773200797650124800000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G018082P03LogY * q11EdgeS003G018082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G018082P03LogY) * q11EdgeS003G018082P03LogP6) / ((1 : Rat) - (q11EdgeS003G018082P03LogY ^ 2))))) = N3.frac (-250346622804911012804459637760083875689796013653234041858500846528521017989537192783729731834429798080803995749189494620434494080510597923391995774523272517657) (992736906325669832497904893627303828787612717251749095205166438722251416519239681280378306301928872256869259718512560144828717034616591066932550041600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (992736906325669832497904893627303828787612717251749095205166438722251416519239681280378306301928872256869259718512560144828717034616591066932550041600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (854437338459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (2978210718977009497493714680881911486362838151755247285615499316166754249557719043841134918905786616770607779155537680434486151103849773200797650124800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-250346622804911012804459637760083875689796013653234041858500846528521017989537192783729731834429798080803995749189494620434494080510597923391995774523272517657 : Int) * 854437338459 + (1 : Int) * 992736906325669832497904893627303828787612717251749095205166438722251416519239681280378306301928872256869259718512560144828717034616591066932550041600000000000) * (2978210718977009497493714680881911486362838151755247285615499316166754249557719043841134918905786616770607779155537680434486151103849773200797650124800000000000 : Int) = (-751039868411247457218684999132589217579618218271360655252483354757582498792868919708277877965870588032388245791679871405906940847167455198760913736369817552971 : Int) * 992736906325669832497904893627303828787612717251749095205166438722251416519239681280378306301928872256869259718512560144828717034616591066932550041600000000000 * 854437338459 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G018082P03LogY * q11EdgeS003G018082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G018082P03LogY) * q11EdgeS003G018082P03LogP6) / ((1 : Rat) - (q11EdgeS003G018082P03LogY ^ 2))))) + ((q11EdgeS003G018082P03LogUp - q11EdgeS003G018082P03LogDown) / q11EdgeS003G018082P03LogDown)) = N3.frac (-751039868411247457218684999132589217579618218271360655252483354757582498792868919708277877965870588032388245791679871405906940847167455198760913736369817552971) (2978210718977009497493714680881911486362838151755247285615499316166754249557719043841134918905786616770607779155537680434486151103849773200797650124800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G018082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (2978210718977009497493714680881911486362838151755247285615499316166754249557719043841134918905786616770607779155537680434486151103849773200797650124800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (29084089052509858373962057430487416859012091325734836773588860509440959468337100037511083192439322429400466593315797660493028819373532941414039552000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-751039868411247457218684999132589217579618218271360655252483354757582498792868919708277877965870588032388245791679871405906940847167455198760913736369817552971 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 2978210718977009497493714680881911486362838151755247285615499316166754249557719043841134918905786616770607779155537680434486151103849773200797650124800000000000) * (29084089052509858373962057430487416859012091325734836773588860509440959468337100037511083192439322429400466593315797660493028819373532941414039552000000000000000000000 : Int) = (32984734936849570546117748568633691669703743533215020994180535528578090890724128136132880424024898134435124828714553705099944085588866843673302179147590307247127779597 : Int) * 2978210718977009497493714680881911486362838151755247285615499316166754249557719043841134918905786616770607779155537680434486151103849773200797650124800000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G018082P03LogY * q11EdgeS003G018082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G018082P03LogY) * q11EdgeS003G018082P03LogP6) / ((1 : Rat) - (q11EdgeS003G018082P03LogY ^ 2))))) + ((q11EdgeS003G018082P03LogUp - q11EdgeS003G018082P03LogDown) / q11EdgeS003G018082P03LogDown)) + ((q11EdgeS003G018082P03LogK : Rat) * L2.hi)) = N3.frac (32984734936849570546117748568633691669703743533215020994180535528578090890724128136132880424024898134435124828714553705099944085588866843673302179147590307247127779597) (29084089052509858373962057430487416859012091325734836773588860509440959468337100037511083192439322429400466593315797660493028819373532941414039552000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (29084089052509858373962057430487416859012091325734836773588860509440959468337100037511083192439322429400466593315797660493028819373532941414039552000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1246973887901 : Int) * 29084089052509858373962057430487416859012091325734836773588860509440959468337100037511083192439322429400466593315797660493028819373532941414039552000000000000000000000 ≤ (32984734936590832835727342213947980184608858737797406704041810545027360087784722379376002488134277736520870220898834998363948043749933927884282890518587180605764544243 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23753316579731307016203094025878162244820594712777928363277688328202816157195959026428981520526443206053935085150635055926473007335919977329927379610671769607699693568 rfl
  have hInt115 : (32984734936590832835727342213947980184608858737797406704041810545027360087784722379376002488134277736520870220898834998363948043749933927884282890518587180605764544243 : Int) * 1099511627776 < ((1246973887901 : Int)+1) * 29084089052509858373962057430487416859012091325734836773588860509440959468337100037511083192439322429400466593315797660493028819373532941414039552000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5330772472778551357758963404609254614191496612956908410311172181238143311141141011082101671912879223346531508165162604566555812037612964084112172389328230392300306431 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G018082P03LogY * q11EdgeS003G018082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G018082P03LogY) * q11EdgeS003G018082P03LogP6) / ((1 : Rat) - (q11EdgeS003G018082P03LogY ^ 2))))) + ((q11EdgeS003G018082P03LogK : Rat) * L2.lo))) = N3.frac (1246973887901) 1099511627776 := root129_rdn_cert (1246973887901 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (29084089052509858373962057430487416859012091325734836773588860509440959468337100037511083192439322429400466593315797660493028819373532941414039552000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1246973887912 : Int)-1) * 29084089052509858373962057430487416859012091325734836773588860509440959468337100037511083192439322429400466593315797660493028819373532941414039552000000000000000000000 < (32984734936849570546117748568633691669703743533215020994180535528578090890724128136132880424024898134435124828714553705099944085588866843673302179147590307247127779597 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17397547173023682771163559586379136875513515308377812144451932648082730579724928626153155597344138025218636234621242306014315463651119990326326997249434445366031286271 rfl
  have hInt119 : (32984734936849570546117748568633691669703743533215020994180535528578090890724128136132880424024898134435124828714553705099944085588866843673302179147590307247127779597 : Int) * 1099511627776 ≤ (1246973887912 : Int) * 29084089052509858373962057430487416859012091325734836773588860509440959468337100037511083192439322429400466593315797660493028819373532941414039552000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11686541879486175602798497844108279983498576017357024629136927861358228888612171411357927595095184404181830358694555354478713355722412951087712554750565554633968713728 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G018082P03LogY * q11EdgeS003G018082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G018082P03LogY) * q11EdgeS003G018082P03LogP6) / ((1 : Rat) - (q11EdgeS003G018082P03LogY ^ 2))))) + ((q11EdgeS003G018082P03LogUp - q11EdgeS003G018082P03LogDown) / q11EdgeS003G018082P03LogDown)) + ((q11EdgeS003G018082P03LogK : Rat) * L2.hi))) = N3.frac (1246973887912) 1099511627776 := root129_rup_cert (1246973887912 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G018082P03LogPositive.lo = N3.frac (1246973887901) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G018082P03LogPositive.hi = N3.frac (155871735989) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1246973887901 : Int) * 1099511627776 = (1246973887901 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G018082P03LogY * q11EdgeS003G018082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G018082P03LogY) * q11EdgeS003G018082P03LogP6) / ((1 : Rat) - (q11EdgeS003G018082P03LogY ^ 2))))) + ((q11EdgeS003G018082P03LogK : Rat) * L2.lo))) = q11EdgeS003G018082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1246973887912 : Int) * 137438953472 = (155871735989 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G018082P03LogY * q11EdgeS003G018082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G018082P03LogY) * q11EdgeS003G018082P03LogP6) / ((1 : Rat) - (q11EdgeS003G018082P03LogY ^ 2))))) + ((q11EdgeS003G018082P03LogUp - q11EdgeS003G018082P03LogDown) / q11EdgeS003G018082P03LogDown)) + ((q11EdgeS003G018082P03LogK : Rat) * L2.hi))) = q11EdgeS003G018082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G018082P03LogValue : QI := ⟨((1246973887901 : Rat) / 1099511627776), ((155871735989 : Rat) / 137438953472)⟩
theorem q11EdgeS003G018082P03LogValue_exact : logI q11EdgeS003G018082P03LogArgument = q11EdgeS003G018082P03LogValue := by
  refine q11LogI082_exact q11EdgeS003G018082P03LogArgument q11EdgeS003G018082P03LogK q11EdgeS003G018082P03LogPositive q11EdgeS003G018082P03LogValue q11EdgeS003G018082P03LogK_exact q11EdgeS003G018082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G018082P03LogArgument = N3.frac (5025386088441959407766597197892239304194161) (1616698554005310210092928593234036251562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1616698554005310210092928593234036251562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1616698554005310210092928593234036251562499 rfl
  have hInt7 : (0 : Int) * 1616698554005310210092928593234036251562500 < (5025386088441959407766597197892239304194161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5025386088441959407766597197892239304194160 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G018082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G018082P03LogPositive.lo = N3.frac (1246973887901) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G018082P03LogPositive.hi = N3.frac (155871735989) (137438953472) := rfl
  have hBridge11 : q11EdgeS003G018082P03LogValue.lo = N3.frac (1246973887901) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G018082P03LogValue.hi = N3.frac (155871735989) (137438953472) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1246973887901 : Int) * 1099511627776 = (1246973887901 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G018082P03LogPositive.lo = q11EdgeS003G018082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (155871735989 : Int) * 137438953472 = (155871735989 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS003G018082P03LogPositive.hi = q11EdgeS003G018082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G018082P03AtanMagnitude : Rat := ((736695791684043703373 : Rat) / 125122110612500000000)
def q11EdgeS003G018082P03AtanReduced : Rat := ((125122110612500000000 : Rat) / 736695791684043703373)
def q11EdgeS003G018082P03AtanRatio : Rat := ((-236207349234043703373 : Rat) / 3071905277348674813492)
def q11EdgeS003G018082P03AtanDown : Rat := ((-84544510199 : Rat) / 1099511627776)
def q11EdgeS003G018082P03AtanUp : Rat := ((-42272255099 : Rat) / 549755813888)
def q11EdgeS003G018082P03AtanIndex : Nat := 1
theorem q11EdgeS003G018082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G018082P03AtanArgument = q11EdgeS003G018082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS003G018082P03AtanArgument = N3.frac (736695791684043703373) (125122110612500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (125122110612500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 125122110612499999999 rfl
  have hInt5 : (0 : Int) * 125122110612500000000 ≤ (736695791684043703373 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 736695791684043703373 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G018082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G018082P03AtanMagnitude = N3.frac (736695791684043703373) (125122110612500000000) := rfl
  have hInt8 : (125122110612500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (125122110612500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (736695791684043703373 : Int) * 125122110612500000000 = (736695791684043703373 : Int) * 125122110612500000000 := rfl
  have hBridge11 : q11EdgeS003G018082P03AtanArgument = q11EdgeS003G018082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G018082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS003G018082P03AtanMagnitude = q11EdgeS003G018082P03AtanReduced := by
  have hBridge1 : q11EdgeS003G018082P03AtanMagnitude = N3.frac (736695791684043703373) (125122110612500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (125122110612500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 125122110612499999999 rfl
  have hInt5 : (1 : Int) * 125122110612500000000 < (736695791684043703373 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 611573681071543703372 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G018082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (125122110612500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (736695791684043703373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (736695791684043703373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 125122110612500000000 * (736695791684043703373 : Int) = (125122110612500000000 : Int) * 1 * (736695791684043703373 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G018082P03AtanMagnitude) = N3.frac (125122110612500000000) (736695791684043703373) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G018082P03AtanReduced = N3.frac (125122110612500000000) (736695791684043703373) := rfl
  have hInt14 : (736695791684043703373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (736695791684043703373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (125122110612500000000 : Int) * 736695791684043703373 = (125122110612500000000 : Int) * 736695791684043703373 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G018082P03AtanMagnitude) = q11EdgeS003G018082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G018082P03AtanIndex_exact : atIdx q11EdgeS003G018082P03AtanReduced = q11EdgeS003G018082P03AtanIndex := by
  have hBridge1 : q11EdgeS003G018082P03AtanReduced = N3.frac (125122110612500000000) (736695791684043703373) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (736695791684043703373 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 736695791684043703372 rfl
  have hInt12 : (1 : Int) * 736695791684043703373 ≤ (125122110612500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 264281093215956296627 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G018082P03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (736695791684043703373 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 736695791684043703372 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (125122110612500000000 : Int) * 8 < (3 : Int) * 736695791684043703373 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1209110490152131110118 rfl
  have hBridge25 : q11EdgeS003G018082P03AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G018082P03AtanIndex]
theorem q11EdgeS003G018082P03AtanRatio_exact : (q11EdgeS003G018082P03AtanReduced - (q11EdgeS003G018082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS003G018082P03AtanReduced * ((q11EdgeS003G018082P03AtanIndex : Rat) / 4)) = q11EdgeS003G018082P03AtanRatio := by
  have hBridge1 : q11EdgeS003G018082P03AtanReduced = N3.frac (125122110612500000000) (736695791684043703373) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G018082P03AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G018082P03AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G018082P03AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G018082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (736695791684043703373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2946783166736174813492 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((125122110612500000000 : Int) * 4 - (1 : Int) * 736695791684043703373) * (2946783166736174813492 : Int) = (-236207349234043703373 : Int) * 736695791684043703373 * 4 := rfl
  have hBridge16 : (q11EdgeS003G018082P03AtanReduced - ((q11EdgeS003G018082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (-236207349234043703373) (2946783166736174813492) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (736695791684043703373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (736695791684043703373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (125122110612500000000 : Int) * (1 : Int) * (736695791684043703373 : Int) = (31280527653125000000 : Int) * 736695791684043703373 * 4 := rfl
  have hBridge22 : (q11EdgeS003G018082P03AtanReduced * ((q11EdgeS003G018082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (31280527653125000000) (736695791684043703373) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (736695791684043703373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (736695791684043703373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 736695791684043703373 + (31280527653125000000 : Int) * 1) * (736695791684043703373 : Int) = (767976319337168703373 : Int) * 1 * 736695791684043703373 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G018082P03AtanReduced * ((q11EdgeS003G018082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (767976319337168703373) (736695791684043703373) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2946783166736174813492 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (736695791684043703373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3071905277348674813492 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (767976319337168703373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-236207349234043703373 : Int) * 736695791684043703373 * (3071905277348674813492 : Int) = (-236207349234043703373 : Int) * 2946783166736174813492 * (767976319337168703373 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G018082P03AtanReduced - ((q11EdgeS003G018082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G018082P03AtanReduced * ((q11EdgeS003G018082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-236207349234043703373) (3071905277348674813492) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G018082P03AtanRatio = N3.frac (-236207349234043703373) (3071905277348674813492) := rfl
  have hInt35 : (3071905277348674813492 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3071905277348674813492 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-236207349234043703373 : Int) * 3071905277348674813492 = (-236207349234043703373 : Int) * 3071905277348674813492 := rfl
  have hBridge38 : ((q11EdgeS003G018082P03AtanReduced - ((q11EdgeS003G018082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G018082P03AtanReduced * ((q11EdgeS003G018082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G018082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G018082P03AtanDown_exact : rdn q11EdgeS003G018082P03AtanRatio = q11EdgeS003G018082P03AtanDown := by
  have hBridge1 : q11EdgeS003G018082P03AtanRatio = N3.frac (-236207349234043703373) (3071905277348674813492) := rfl
  have hInt2 : 0 < (3071905277348674813492 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-84544510199 : Int) * 3071905277348674813492 ≤ (-236207349234043703373 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2189462358038285116460 rfl
  have hInt4 : (-236207349234043703373 : Int) * 1099511627776 < ((-84544510199 : Int)+1) * 3071905277348674813492 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 882442919310389697031 rfl
  have hBridge5 : (rdn q11EdgeS003G018082P03AtanRatio) = N3.frac (-84544510199) 1099511627776 := root129_rdn_cert (-84544510199 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G018082P03AtanDown = N3.frac (-84544510199) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-84544510199 : Int) * 1099511627776 = (-84544510199 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G018082P03AtanRatio) = q11EdgeS003G018082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G018082P03AtanUp_exact : rup q11EdgeS003G018082P03AtanRatio = q11EdgeS003G018082P03AtanUp := by
  have hBridge1 : q11EdgeS003G018082P03AtanRatio = N3.frac (-236207349234043703373) (3071905277348674813492) := rfl
  have hInt2 : 0 < (3071905277348674813492 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-84544510198 : Int)-1) * 3071905277348674813492 < (-236207349234043703373 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2189462358038285116459 rfl
  have hInt4 : (-236207349234043703373 : Int) * 1099511627776 ≤ (-84544510198 : Int) * 3071905277348674813492 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 882442919310389697032 rfl
  have hBridge5 : (rup q11EdgeS003G018082P03AtanRatio) = N3.frac (-84544510198) 1099511627776 := root129_rup_cert (-84544510198 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G018082P03AtanUp = N3.frac (-42272255099) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-84544510198 : Int) * 549755813888 = (-42272255099 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G018082P03AtanRatio) = q11EdgeS003G018082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G018082P03AtanH0 : Rat := ((8929924097533804158108493959342116152330511078659218595872882950203541970273760335164073913064697909489070400958014854767253 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS003G018082P03AtanH1 : Rat := ((2458349905004207058016344911650676782662591823872891900158568949367710652684014691154868844975195387 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS003G018082P03AtanH2 : Rat := ((1219277670887420020416335625574397075185482009567947463967782371014310527093 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G018082P03AtanH3 : Rat := ((144026513891603859566943770068686581475912323109535 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G018082P03AtanH4 : Rat := ((13233854047917821586591527 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G018082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G018082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G018082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G018082P03AtanP1 : Rat := ((7147774204788815019601 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G018082P03AtanP2 : Rat := ((51090676082644376914285793480356126014199201 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G018082P03AtanP3 : Rat := ((365184616608746342069144579794115678338789342175561972741133538801 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G018082P03AtanP4 : Rat := ((2610257182581690175129403527766109009229558299945884634029251291872008369512269309038401 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G018082P03AtanP5 : Rat := ((18657528957522133227152019868951601288089296556526205503354648190307484862677271482625643479026921011276698001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G018082P03AtanP6 : Rat := ((133359804207677054710422526623754970149831645196628534857955710396773974013056941330786191346193986317803033607763073479693372517601 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G018082P03AtanH6_exact : hsum (-q11EdgeS003G018082P03AtanDown ^ 2) 6 0 = q11EdgeS003G018082P03AtanH6 := by
  have hBridge1 : q11EdgeS003G018082P03AtanDown = N3.frac (-84544510199) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-84544510199 : Int) * (-84544510199 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7147774204788815019601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G018082P03AtanDown * q11EdgeS003G018082P03AtanDown) = N3.frac (7147774204788815019601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P03AtanDown ^ 2) = (q11EdgeS003G018082P03AtanDown * q11EdgeS003G018082P03AtanDown) := pow_two q11EdgeS003G018082P03AtanDown
  have hBridge8 : (q11EdgeS003G018082P03AtanDown ^ 2) = N3.frac (7147774204788815019601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G018082P03AtanDown ^ 2)) = N3.frac (-7147774204788815019601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7147774204788815019601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G018082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G018082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G018082P03AtanH5_exact : hsum (-q11EdgeS003G018082P03AtanDown ^ 2) 5 1 = q11EdgeS003G018082P03AtanH5 := by
  have hBridge1 : q11EdgeS003G018082P03AtanDown = N3.frac (-84544510199) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-84544510199 : Int) * (-84544510199 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7147774204788815019601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G018082P03AtanDown * q11EdgeS003G018082P03AtanDown) = N3.frac (7147774204788815019601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P03AtanDown ^ 2) = (q11EdgeS003G018082P03AtanDown * q11EdgeS003G018082P03AtanDown) := pow_two q11EdgeS003G018082P03AtanDown
  have hBridge8 : (q11EdgeS003G018082P03AtanDown ^ 2) = N3.frac (7147774204788815019601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G018082P03AtanDown ^ 2)) = N3.frac (-7147774204788815019601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7147774204788815019601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G018082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G018082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-7147774204788815019601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G018082P03AtanDown ^ 2)) * q11EdgeS003G018082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G018082P03AtanDown ^ 2)) * q11EdgeS003G018082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G018082P03AtanDown ^ 2)) * q11EdgeS003G018082P03AtanH6)) = q11EdgeS003G018082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G018082P03AtanDown ^ 2) 5 0 q11EdgeS003G018082P03AtanH6 q11EdgeS003G018082P03AtanH5 q11EdgeS003G018082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_a6e06f65e1647c60 : q11EdgeS003G018082P03AtanH4 = N3.frac (13233854047917821586591527) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G018082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082P03AtanH4_exact : hsum (-q11EdgeS003G018082P03AtanDown ^ 2) 4 2 = q11EdgeS003G018082P03AtanH4 := by
  have hBridge1 : q11EdgeS003G018082P03AtanDown = N3.frac (-84544510199) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-84544510199 : Int) * (-84544510199 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7147774204788815019601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G018082P03AtanDown * q11EdgeS003G018082P03AtanDown) = N3.frac (7147774204788815019601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P03AtanDown ^ 2) = (q11EdgeS003G018082P03AtanDown * q11EdgeS003G018082P03AtanDown) := pow_two q11EdgeS003G018082P03AtanDown
  have hBridge8 : (q11EdgeS003G018082P03AtanDown ^ 2) = N3.frac (7147774204788815019601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G018082P03AtanDown ^ 2)) = N3.frac (-7147774204788815019601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7147774204788815019601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G018082P03AtanH4 = N3.frac (13233854047917821586591527) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a6e06f65e1647c60
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G018082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-7147774204788815019601 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-7147774204788815019601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G018082P03AtanDown ^ 2)) * q11EdgeS003G018082P03AtanH5) = N3.frac (-7147774204788815019601) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-7147774204788815019601 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13233854047917821586591527 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G018082P03AtanDown ^ 2)) * q11EdgeS003G018082P03AtanH5)) = N3.frac (13233854047917821586591527) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13233854047917821586591527 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13233854047917821586591527 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G018082P03AtanDown ^ 2)) * q11EdgeS003G018082P03AtanH5)) = q11EdgeS003G018082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G018082P03AtanDown ^ 2) 4 1 q11EdgeS003G018082P03AtanH5 q11EdgeS003G018082P03AtanH4 q11EdgeS003G018082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d1c55dc16f06eebe : q11EdgeS003G018082P03AtanH3 = N3.frac (144026513891603859566943770068686581475912323109535) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G018082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082P03AtanH3_exact : hsum (-q11EdgeS003G018082P03AtanDown ^ 2) 3 3 = q11EdgeS003G018082P03AtanH3 := by
  have hBridge1 : q11EdgeS003G018082P03AtanDown = N3.frac (-84544510199) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-84544510199 : Int) * (-84544510199 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7147774204788815019601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G018082P03AtanDown * q11EdgeS003G018082P03AtanDown) = N3.frac (7147774204788815019601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P03AtanDown ^ 2) = (q11EdgeS003G018082P03AtanDown * q11EdgeS003G018082P03AtanDown) := pow_two q11EdgeS003G018082P03AtanDown
  have hBridge8 : (q11EdgeS003G018082P03AtanDown ^ 2) = N3.frac (7147774204788815019601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G018082P03AtanDown ^ 2)) = N3.frac (-7147774204788815019601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7147774204788815019601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G018082P03AtanH3 = N3.frac (144026513891603859566943770068686581475912323109535) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d1c55dc16f06eebe
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G018082P03AtanH4 = N3.frac (13233854047917821586591527) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a6e06f65e1647c60
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-7147774204788815019601 : Int) * (13233854047917821586591527 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-94592600593647047888718338603633924289285520727 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G018082P03AtanDown ^ 2)) * q11EdgeS003G018082P03AtanH4) = N3.frac (-94592600593647047888718338603633924289285520727) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-94592600593647047888718338603633924289285520727 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144026513891603859566943770068686581475912323109535 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G018082P03AtanDown ^ 2)) * q11EdgeS003G018082P03AtanH4)) = N3.frac (144026513891603859566943770068686581475912323109535) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144026513891603859566943770068686581475912323109535 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144026513891603859566943770068686581475912323109535 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G018082P03AtanDown ^ 2)) * q11EdgeS003G018082P03AtanH4)) = q11EdgeS003G018082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G018082P03AtanDown ^ 2) 3 2 q11EdgeS003G018082P03AtanH4 q11EdgeS003G018082P03AtanH3 q11EdgeS003G018082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e8515bee9317deea : q11EdgeS003G018082P03AtanH2 = N3.frac (1219277670887420020416335625574397075185482009567947463967782371014310527093) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G018082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082P03AtanH2_exact : hsum (-q11EdgeS003G018082P03AtanDown ^ 2) 2 4 = q11EdgeS003G018082P03AtanH2 := by
  have hBridge1 : q11EdgeS003G018082P03AtanDown = N3.frac (-84544510199) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-84544510199 : Int) * (-84544510199 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7147774204788815019601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G018082P03AtanDown * q11EdgeS003G018082P03AtanDown) = N3.frac (7147774204788815019601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P03AtanDown ^ 2) = (q11EdgeS003G018082P03AtanDown * q11EdgeS003G018082P03AtanDown) := pow_two q11EdgeS003G018082P03AtanDown
  have hBridge8 : (q11EdgeS003G018082P03AtanDown ^ 2) = N3.frac (7147774204788815019601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G018082P03AtanDown ^ 2)) = N3.frac (-7147774204788815019601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7147774204788815019601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G018082P03AtanH2 = N3.frac (1219277670887420020416335625574397075185482009567947463967782371014310527093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e8515bee9317deea
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G018082P03AtanH3 = N3.frac (144026513891603859566943770068686581475912323109535) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d1c55dc16f06eebe
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-7147774204788815019601 : Int) * (144026513891603859566943770068686581475912323109535 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1029469000800063996977908488089091256592866193371294802098145296294995535 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G018082P03AtanDown ^ 2)) * q11EdgeS003G018082P03AtanH3) = N3.frac (-1029469000800063996977908488089091256592866193371294802098145296294995535) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1029469000800063996977908488089091256592866193371294802098145296294995535 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1219277670887420020416335625574397075185482009567947463967782371014310527093 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G018082P03AtanDown ^ 2)) * q11EdgeS003G018082P03AtanH3)) = N3.frac (1219277670887420020416335625574397075185482009567947463967782371014310527093) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1219277670887420020416335625574397075185482009567947463967782371014310527093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1219277670887420020416335625574397075185482009567947463967782371014310527093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G018082P03AtanDown ^ 2)) * q11EdgeS003G018082P03AtanH3)) = q11EdgeS003G018082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G018082P03AtanDown ^ 2) 2 3 q11EdgeS003G018082P03AtanH3 q11EdgeS003G018082P03AtanH2 q11EdgeS003G018082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_00d9232343668450 : q11EdgeS003G018082P03AtanH1 = N3.frac (2458349905004207058016344911650676782662591823872891900158568949367710652684014691154868844975195387) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G018082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082P03AtanH1_exact : hsum (-q11EdgeS003G018082P03AtanDown ^ 2) 1 5 = q11EdgeS003G018082P03AtanH1 := by
  have hBridge1 : q11EdgeS003G018082P03AtanDown = N3.frac (-84544510199) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-84544510199 : Int) * (-84544510199 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7147774204788815019601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G018082P03AtanDown * q11EdgeS003G018082P03AtanDown) = N3.frac (7147774204788815019601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P03AtanDown ^ 2) = (q11EdgeS003G018082P03AtanDown * q11EdgeS003G018082P03AtanDown) := pow_two q11EdgeS003G018082P03AtanDown
  have hBridge8 : (q11EdgeS003G018082P03AtanDown ^ 2) = N3.frac (7147774204788815019601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G018082P03AtanDown ^ 2)) = N3.frac (-7147774204788815019601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7147774204788815019601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G018082P03AtanH1 = N3.frac (2458349905004207058016344911650676782662591823872891900158568949367710652684014691154868844975195387) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_00d9232343668450
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G018082P03AtanH2 = N3.frac (1219277670887420020416335625574397075185482009567947463967782371014310527093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e8515bee9317deea
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-7147774204788815019601 : Int) * (1219277670887420020416335625574397075185482009567947463967782371014310527093 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-8715121484444087149905158975155909703531899449042049130264107666953130592625144121652365436549893 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G018082P03AtanDown ^ 2)) * q11EdgeS003G018082P03AtanH2) = N3.frac (-8715121484444087149905158975155909703531899449042049130264107666953130592625144121652365436549893) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-8715121484444087149905158975155909703531899449042049130264107666953130592625144121652365436549893 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2458349905004207058016344911650676782662591823872891900158568949367710652684014691154868844975195387 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G018082P03AtanDown ^ 2)) * q11EdgeS003G018082P03AtanH2)) = N3.frac (2458349905004207058016344911650676782662591823872891900158568949367710652684014691154868844975195387) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2458349905004207058016344911650676782662591823872891900158568949367710652684014691154868844975195387 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2458349905004207058016344911650676782662591823872891900158568949367710652684014691154868844975195387 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G018082P03AtanDown ^ 2)) * q11EdgeS003G018082P03AtanH2)) = q11EdgeS003G018082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G018082P03AtanDown ^ 2) 1 4 q11EdgeS003G018082P03AtanH2 q11EdgeS003G018082P03AtanH1 q11EdgeS003G018082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_512a1a248c99ac28 : q11EdgeS003G018082P03AtanH0 = N3.frac (8929924097533804158108493959342116152330511078659218595872882950203541970273760335164073913064697909489070400958014854767253) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G018082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082P03AtanH0_exact : hsum (-q11EdgeS003G018082P03AtanDown ^ 2) 0 6 = q11EdgeS003G018082P03AtanH0 := by
  have hBridge1 : q11EdgeS003G018082P03AtanDown = N3.frac (-84544510199) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-84544510199 : Int) * (-84544510199 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7147774204788815019601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G018082P03AtanDown * q11EdgeS003G018082P03AtanDown) = N3.frac (7147774204788815019601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P03AtanDown ^ 2) = (q11EdgeS003G018082P03AtanDown * q11EdgeS003G018082P03AtanDown) := pow_two q11EdgeS003G018082P03AtanDown
  have hBridge8 : (q11EdgeS003G018082P03AtanDown ^ 2) = N3.frac (7147774204788815019601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G018082P03AtanDown ^ 2)) = N3.frac (-7147774204788815019601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7147774204788815019601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G018082P03AtanH0 = N3.frac (8929924097533804158108493959342116152330511078659218595872882950203541970273760335164073913064697909489070400958014854767253) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_512a1a248c99ac28
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G018082P03AtanH1 = N3.frac (2458349905004207058016344911650676782662591823872891900158568949367710652684014691154868844975195387) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_00d9232343668450
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-7147774204788815019601 : Int) * (2458349905004207058016344911650676782662591823872891900158568949367710652684014691154868844975195387 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-17571730037334105049265971648319992221919493494040876085351720209802040014594404227647236050979676436334089927555209780587 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G018082P03AtanDown ^ 2)) * q11EdgeS003G018082P03AtanH1) = N3.frac (-17571730037334105049265971648319992221919493494040876085351720209802040014594404227647236050979676436334089927555209780587) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-17571730037334105049265971648319992221919493494040876085351720209802040014594404227647236050979676436334089927555209780587 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8929924097533804158108493959342116152330511078659218595872882950203541970273760335164073913064697909489070400958014854767253 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G018082P03AtanDown ^ 2)) * q11EdgeS003G018082P03AtanH1)) = N3.frac (8929924097533804158108493959342116152330511078659218595872882950203541970273760335164073913064697909489070400958014854767253) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8929924097533804158108493959342116152330511078659218595872882950203541970273760335164073913064697909489070400958014854767253 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8929924097533804158108493959342116152330511078659218595872882950203541970273760335164073913064697909489070400958014854767253 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G018082P03AtanDown ^ 2)) * q11EdgeS003G018082P03AtanH1)) = q11EdgeS003G018082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G018082P03AtanDown ^ 2) 0 5 q11EdgeS003G018082P03AtanH1 q11EdgeS003G018082P03AtanH0 q11EdgeS003G018082P03AtanH1_exact hBridge33
theorem q11EdgeS003G018082P03AtanP0_exact : (q11EdgeS003G018082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G018082P03AtanP0 := by
  have hBridge1 : q11EdgeS003G018082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G018082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a9bc689fb29f1f59 : q11EdgeS003G018082P03AtanP1 = N3.frac (7147774204788815019601) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G018082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082P03AtanP1_exact : (q11EdgeS003G018082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G018082P03AtanP1 := by
  have hBridge1 : q11EdgeS003G018082P03AtanP1 = N3.frac (7147774204788815019601) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a9bc689fb29f1f59
  have hBridge2 : q11EdgeS003G018082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G018082P03AtanDown = N3.frac (-84544510199) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-84544510199 : Int) * (-84544510199 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7147774204788815019601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G018082P03AtanDown * q11EdgeS003G018082P03AtanDown) = N3.frac (7147774204788815019601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082P03AtanDown ^ 2) = (q11EdgeS003G018082P03AtanDown * q11EdgeS003G018082P03AtanDown) := pow_two q11EdgeS003G018082P03AtanDown
  have hBridge10 : (q11EdgeS003G018082P03AtanDown ^ 2) = N3.frac (7147774204788815019601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (7147774204788815019601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7147774204788815019601 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G018082P03AtanP0 * (q11EdgeS003G018082P03AtanDown ^ 2)) = N3.frac (7147774204788815019601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7147774204788815019601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (7147774204788815019601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G018082P03AtanP0 * (q11EdgeS003G018082P03AtanDown ^ 2)) = q11EdgeS003G018082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082P03AtanDown ^ 2) 0 q11EdgeS003G018082P03AtanP0 q11EdgeS003G018082P03AtanP1 q11EdgeS003G018082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_2c0d042864aa3c56 : q11EdgeS003G018082P03AtanP2 = N3.frac (51090676082644376914285793480356126014199201) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G018082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082P03AtanP2_exact : (q11EdgeS003G018082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G018082P03AtanP2 := by
  have hBridge1 : q11EdgeS003G018082P03AtanP2 = N3.frac (51090676082644376914285793480356126014199201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2c0d042864aa3c56
  have hBridge2 : q11EdgeS003G018082P03AtanP1 = N3.frac (7147774204788815019601) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a9bc689fb29f1f59
  have hBridge3 : q11EdgeS003G018082P03AtanDown = N3.frac (-84544510199) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-84544510199 : Int) * (-84544510199 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7147774204788815019601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G018082P03AtanDown * q11EdgeS003G018082P03AtanDown) = N3.frac (7147774204788815019601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082P03AtanDown ^ 2) = (q11EdgeS003G018082P03AtanDown * q11EdgeS003G018082P03AtanDown) := pow_two q11EdgeS003G018082P03AtanDown
  have hBridge10 : (q11EdgeS003G018082P03AtanDown ^ 2) = N3.frac (7147774204788815019601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7147774204788815019601 : Int) * (7147774204788815019601 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (51090676082644376914285793480356126014199201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G018082P03AtanP1 * (q11EdgeS003G018082P03AtanDown ^ 2)) = N3.frac (51090676082644376914285793480356126014199201) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (51090676082644376914285793480356126014199201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (51090676082644376914285793480356126014199201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G018082P03AtanP1 * (q11EdgeS003G018082P03AtanDown ^ 2)) = q11EdgeS003G018082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082P03AtanDown ^ 2) 1 q11EdgeS003G018082P03AtanP1 q11EdgeS003G018082P03AtanP2 q11EdgeS003G018082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_1382ce6c9e9804be : q11EdgeS003G018082P03AtanP3 = N3.frac (365184616608746342069144579794115678338789342175561972741133538801) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G018082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082P03AtanP3_exact : (q11EdgeS003G018082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G018082P03AtanP3 := by
  have hBridge1 : q11EdgeS003G018082P03AtanP3 = N3.frac (365184616608746342069144579794115678338789342175561972741133538801) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1382ce6c9e9804be
  have hBridge2 : q11EdgeS003G018082P03AtanP2 = N3.frac (51090676082644376914285793480356126014199201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2c0d042864aa3c56
  have hBridge3 : q11EdgeS003G018082P03AtanDown = N3.frac (-84544510199) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-84544510199 : Int) * (-84544510199 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7147774204788815019601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G018082P03AtanDown * q11EdgeS003G018082P03AtanDown) = N3.frac (7147774204788815019601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082P03AtanDown ^ 2) = (q11EdgeS003G018082P03AtanDown * q11EdgeS003G018082P03AtanDown) := pow_two q11EdgeS003G018082P03AtanDown
  have hBridge10 : (q11EdgeS003G018082P03AtanDown ^ 2) = N3.frac (7147774204788815019601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (51090676082644376914285793480356126014199201 : Int) * (7147774204788815019601 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (365184616608746342069144579794115678338789342175561972741133538801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G018082P03AtanP2 * (q11EdgeS003G018082P03AtanDown ^ 2)) = N3.frac (365184616608746342069144579794115678338789342175561972741133538801) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (365184616608746342069144579794115678338789342175561972741133538801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (365184616608746342069144579794115678338789342175561972741133538801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G018082P03AtanP2 * (q11EdgeS003G018082P03AtanDown ^ 2)) = q11EdgeS003G018082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082P03AtanDown ^ 2) 2 q11EdgeS003G018082P03AtanP2 q11EdgeS003G018082P03AtanP3 q11EdgeS003G018082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_1112b500520d6fa7 : q11EdgeS003G018082P03AtanP4 = N3.frac (2610257182581690175129403527766109009229558299945884634029251291872008369512269309038401) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G018082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082P03AtanP4_exact : (q11EdgeS003G018082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G018082P03AtanP4 := by
  have hBridge1 : q11EdgeS003G018082P03AtanP4 = N3.frac (2610257182581690175129403527766109009229558299945884634029251291872008369512269309038401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1112b500520d6fa7
  have hBridge2 : q11EdgeS003G018082P03AtanP3 = N3.frac (365184616608746342069144579794115678338789342175561972741133538801) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1382ce6c9e9804be
  have hBridge3 : q11EdgeS003G018082P03AtanDown = N3.frac (-84544510199) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-84544510199 : Int) * (-84544510199 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7147774204788815019601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G018082P03AtanDown * q11EdgeS003G018082P03AtanDown) = N3.frac (7147774204788815019601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082P03AtanDown ^ 2) = (q11EdgeS003G018082P03AtanDown * q11EdgeS003G018082P03AtanDown) := pow_two q11EdgeS003G018082P03AtanDown
  have hBridge10 : (q11EdgeS003G018082P03AtanDown ^ 2) = N3.frac (7147774204788815019601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (365184616608746342069144579794115678338789342175561972741133538801 : Int) * (7147774204788815019601 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (2610257182581690175129403527766109009229558299945884634029251291872008369512269309038401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G018082P03AtanP3 * (q11EdgeS003G018082P03AtanDown ^ 2)) = N3.frac (2610257182581690175129403527766109009229558299945884634029251291872008369512269309038401) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2610257182581690175129403527766109009229558299945884634029251291872008369512269309038401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (2610257182581690175129403527766109009229558299945884634029251291872008369512269309038401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G018082P03AtanP3 * (q11EdgeS003G018082P03AtanDown ^ 2)) = q11EdgeS003G018082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082P03AtanDown ^ 2) 3 q11EdgeS003G018082P03AtanP3 q11EdgeS003G018082P03AtanP4 q11EdgeS003G018082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_4e2070b8f6facd38 : q11EdgeS003G018082P03AtanP5 = N3.frac (18657528957522133227152019868951601288089296556526205503354648190307484862677271482625643479026921011276698001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G018082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082P03AtanP5_exact : (q11EdgeS003G018082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G018082P03AtanP5 := by
  have hBridge1 : q11EdgeS003G018082P03AtanP5 = N3.frac (18657528957522133227152019868951601288089296556526205503354648190307484862677271482625643479026921011276698001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4e2070b8f6facd38
  have hBridge2 : q11EdgeS003G018082P03AtanP4 = N3.frac (2610257182581690175129403527766109009229558299945884634029251291872008369512269309038401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1112b500520d6fa7
  have hBridge3 : q11EdgeS003G018082P03AtanDown = N3.frac (-84544510199) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-84544510199 : Int) * (-84544510199 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7147774204788815019601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G018082P03AtanDown * q11EdgeS003G018082P03AtanDown) = N3.frac (7147774204788815019601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082P03AtanDown ^ 2) = (q11EdgeS003G018082P03AtanDown * q11EdgeS003G018082P03AtanDown) := pow_two q11EdgeS003G018082P03AtanDown
  have hBridge10 : (q11EdgeS003G018082P03AtanDown ^ 2) = N3.frac (7147774204788815019601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2610257182581690175129403527766109009229558299945884634029251291872008369512269309038401 : Int) * (7147774204788815019601 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (18657528957522133227152019868951601288089296556526205503354648190307484862677271482625643479026921011276698001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G018082P03AtanP4 * (q11EdgeS003G018082P03AtanDown ^ 2)) = N3.frac (18657528957522133227152019868951601288089296556526205503354648190307484862677271482625643479026921011276698001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18657528957522133227152019868951601288089296556526205503354648190307484862677271482625643479026921011276698001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (18657528957522133227152019868951601288089296556526205503354648190307484862677271482625643479026921011276698001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G018082P03AtanP4 * (q11EdgeS003G018082P03AtanDown ^ 2)) = q11EdgeS003G018082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082P03AtanDown ^ 2) 4 q11EdgeS003G018082P03AtanP4 q11EdgeS003G018082P03AtanP5 q11EdgeS003G018082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_dac9c610bfcb7484 : q11EdgeS003G018082P03AtanP6 = N3.frac (133359804207677054710422526623754970149831645196628534857955710396773974013056941330786191346193986317803033607763073479693372517601) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G018082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082P03AtanP6_exact : (q11EdgeS003G018082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G018082P03AtanP6 := by
  have hBridge1 : q11EdgeS003G018082P03AtanP6 = N3.frac (133359804207677054710422526623754970149831645196628534857955710396773974013056941330786191346193986317803033607763073479693372517601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_dac9c610bfcb7484
  have hBridge2 : q11EdgeS003G018082P03AtanP5 = N3.frac (18657528957522133227152019868951601288089296556526205503354648190307484862677271482625643479026921011276698001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4e2070b8f6facd38
  have hBridge3 : q11EdgeS003G018082P03AtanDown = N3.frac (-84544510199) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-84544510199 : Int) * (-84544510199 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7147774204788815019601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G018082P03AtanDown * q11EdgeS003G018082P03AtanDown) = N3.frac (7147774204788815019601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082P03AtanDown ^ 2) = (q11EdgeS003G018082P03AtanDown * q11EdgeS003G018082P03AtanDown) := pow_two q11EdgeS003G018082P03AtanDown
  have hBridge10 : (q11EdgeS003G018082P03AtanDown ^ 2) = N3.frac (7147774204788815019601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18657528957522133227152019868951601288089296556526205503354648190307484862677271482625643479026921011276698001 : Int) * (7147774204788815019601 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (133359804207677054710422526623754970149831645196628534857955710396773974013056941330786191346193986317803033607763073479693372517601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G018082P03AtanP5 * (q11EdgeS003G018082P03AtanDown ^ 2)) = N3.frac (133359804207677054710422526623754970149831645196628534857955710396773974013056941330786191346193986317803033607763073479693372517601) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (133359804207677054710422526623754970149831645196628534857955710396773974013056941330786191346193986317803033607763073479693372517601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (133359804207677054710422526623754970149831645196628534857955710396773974013056941330786191346193986317803033607763073479693372517601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G018082P03AtanP5 * (q11EdgeS003G018082P03AtanDown ^ 2)) = q11EdgeS003G018082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082P03AtanDown ^ 2) 5 q11EdgeS003G018082P03AtanP5 q11EdgeS003G018082P03AtanP6 q11EdgeS003G018082P03AtanP5_exact hBridge19
def q11EdgeS003G018082P03AtanSeries : QI := ⟨((-11865230660968858497111194927312658860993955827406401445196566786717060251877129346742367804449401300758750881149539475877032585931679003228964368210325488059471 : Rat) / (45045 * 2 ^ 520)), ((-11865230660828161199025675137160722993041747023254266941842370928204666336486237139458483734642081039149592275633943651467010060675379089071818032722026664770481 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G018082P03AtanShifted : QI := ⟨((2480650872452304577122534793241772846840298473819645653700516564935829763011427112748706223948526687328241089612840589624617657084546561156384174812810182514210580988325159649 : Rat) / (4295825958251953125 * 2 ^ 520)), ((2480650872465722517109216216500794527916688599632820460374148001437079944930245187337758125050923430957412394747536696043129509120348369457110921890537124529813398247577066783 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G018082P03AtanPositive : QI := ⟨((20680722105994774412863752411364603929012744214299106097513634325235537209254456465270847822648963920529264431250316398367099706339383725949992850088077819613671521484568945377 : Rat) / (4295825958251953125 * 2 ^ 520)), ((20680722106008192352924158774589966465356506405059080506093065082218792317894411969697844897180884946820794187039422681165042403718448505950024692826359465394317930506452573471 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G018082P03AtanValue : QI := ⟨((192766301647 : Rat) / 137438953472), ((771065206589 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_f4fbf06f58c36ff0 : q11EdgeS003G018082P03AtanSeries.lo = N3.frac (-11865230660968858497111194927312658860993955827406401445196566786717060251877129346742367804449401300758750881149539475877032585931679003228964368210325488059471) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G018082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d9bb198f62736a12 : q11EdgeS003G018082P03AtanSeries.hi = N3.frac (-11865230660828161199025675137160722993041747023254266941842370928204666336486237139458483734642081039149592275633943651467010060675379089071818032722026664770481) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G018082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082P03AtanSeries_exact : atser q11EdgeS003G018082P03AtanRatio = q11EdgeS003G018082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G018082P03AtanRatio q11EdgeS003G018082P03AtanDown q11EdgeS003G018082P03AtanUp q11EdgeS003G018082P03AtanH0 q11EdgeS003G018082P03AtanP6 q11EdgeS003G018082P03AtanSeries
    q11EdgeS003G018082P03AtanDown_exact q11EdgeS003G018082P03AtanUp_exact q11EdgeS003G018082P03AtanH0_exact q11EdgeS003G018082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G018082P03AtanDown = N3.frac (-84544510199) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G018082P03AtanUp = N3.frac (-42272255099) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G018082P03AtanH0 = N3.frac (8929924097533804158108493959342116152330511078659218595872882950203541970273760335164073913064697909489070400958014854767253) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_512a1a248c99ac28
  have hBridge7 : q11EdgeS003G018082P03AtanP6 = N3.frac (133359804207677054710422526623754970149831645196628534857955710396773974013056941330786191346193986317803033607763073479693372517601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_dac9c610bfcb7484
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-84544510199 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 84544510198 rfl
  have hBridge11 : q11EdgeS003G018082P03AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-84544510199 : Int) * (8929924097533804158108493959342116152330511078659218595872882950203541970273760335164073913064697909489070400958014854767253 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-754976058940242576392472176094129430370949531508586797824145411891016563231734485478360705281488191755652691392823906259663525029713347 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G018082P03AtanDown * q11EdgeS003G018082P03AtanH0) = N3.frac (-754976058940242576392472176094129430370949531508586797824145411891016563231734485478360705281488191755652691392823906259663525029713347) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G018082P03AtanDown) = N3.frac (84544510199) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-84544510199) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (84544510199 : Int) * (133359804207677054710422526623754970149831645196628534857955710396773974013056941330786191346193986317803033607763073479693372517601 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (11274839326972595866063598293741401109509382085459310525712863573930347582644653535508397786956663016077965030124664931379522752207024051512599 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G018082P03AtanDown) * q11EdgeS003G018082P03AtanP6) = N3.frac (11274839326972595866063598293741401109509382085459310525712863573930347582644653535508397786956663016077965030124664931379522752207024051512599) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (11274839326972595866063598293741401109509382085459310525712863573930347582644653535508397786956663016077965030124664931379522752207024051512599 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (11274839326972595866063598293741401109509382085459310525712863573930347582644653535508397786956663016077965030124664931379522752207024051512599 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G018082P03AtanDown) * q11EdgeS003G018082P03AtanP6) / (13 : Rat)) = N3.frac (11274839326972595866063598293741401109509382085459310525712863573930347582644653535508397786956663016077965030124664931379522752207024051512599) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-754976058940242576392472176094129430370949531508586797824145411891016563231734485478360705281488191755652691392823906259663525029713347 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (11274839326972595866063598293741401109509382085459310525712863573930347582644653535508397786956663016077965030124664931379522752207024051512599 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-11865230660968858497111194927312658860993955827406401445196566786717060251877129346742367804449401300758750881149539475877032585931679003228964368210325488059471 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G018082P03AtanDown * q11EdgeS003G018082P03AtanH0) - (((-q11EdgeS003G018082P03AtanDown) * q11EdgeS003G018082P03AtanP6) / (13 : Rat))) = N3.frac (-11865230660968858497111194927312658860993955827406401445196566786717060251877129346742367804449401300758750881149539475877032585931679003228964368210325488059471) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-754976058940242576392472176094129430370949531508586797824145411891016563231734485478360705281488191755652691392823906259663525029713347 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (11274839326972595866063598293741401109509382085459310525712863573930347582644653535508397786956663016077965030124664931379522752207024051512599 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-11865230660968780362474659007223307040257780199496712545178714553695117061732562009433620077000400227562087271474838055579373822003704543136291573533648505748401 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G018082P03AtanDown * q11EdgeS003G018082P03AtanH0) + (((-q11EdgeS003G018082P03AtanDown) * q11EdgeS003G018082P03AtanP6) / (13 : Rat))) = N3.frac (-11865230660968780362474659007223307040257780199496712545178714553695117061732562009433620077000400227562087271474838055579373822003704543136291573533648505748401) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-42272255099 : Int) * 1099511627776 - (-84544510199 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G018082P03AtanUp - q11EdgeS003G018082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-11865230660968780362474659007223307040257780199496712545178714553695117061732562009433620077000400227562087271474838055579373822003704543136291573533648505748401 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-11865230660828161199025675137160722993041747023254266941842370928204666336486237139458483734642081039149592275633943651467010060675379089071818032722026664770481 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G018082P03AtanDown * q11EdgeS003G018082P03AtanH0) + (((-q11EdgeS003G018082P03AtanDown) * q11EdgeS003G018082P03AtanP6) / (13 : Rat))) + (q11EdgeS003G018082P03AtanUp - q11EdgeS003G018082P03AtanDown)) = N3.frac (-11865230660828161199025675137160722993041747023254266941842370928204666336486237139458483734642081039149592275633943651467010060675379089071818032722026664770481) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G018082P03AtanSeries.lo = N3.frac (-11865230660968858497111194927312658860993955827406401445196566786717060251877129346742367804449401300758750881149539475877032585931679003228964368210325488059471) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f4fbf06f58c36ff0
  have hBridge53 : q11EdgeS003G018082P03AtanSeries.hi = N3.frac (-11865230660828161199025675137160722993041747023254266941842370928204666336486237139458483734642081039149592275633943651467010060675379089071818032722026664770481) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d9bb198f62736a12
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-11865230660968858497111194927312658860993955827406401445196566786717060251877129346742367804449401300758750881149539475877032585931679003228964368210325488059471 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-11865230660968858497111194927312658860993955827406401445196566786717060251877129346742367804449401300758750881149539475877032585931679003228964368210325488059471 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G018082P03AtanDown * q11EdgeS003G018082P03AtanH0) - (((-q11EdgeS003G018082P03AtanDown) * q11EdgeS003G018082P03AtanP6) / (13 : Rat))) = q11EdgeS003G018082P03AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-11865230660828161199025675137160722993041747023254266941842370928204666336486237139458483734642081039149592275633943651467010060675379089071818032722026664770481 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-11865230660828161199025675137160722993041747023254266941842370928204666336486237139458483734642081039149592275633943651467010060675379089071818032722026664770481 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G018082P03AtanDown * q11EdgeS003G018082P03AtanH0) + (((-q11EdgeS003G018082P03AtanDown) * q11EdgeS003G018082P03AtanP6) / (13 : Rat))) + (q11EdgeS003G018082P03AtanUp - q11EdgeS003G018082P03AtanDown)) = q11EdgeS003G018082P03AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_f44c94395acc2005 : q11EdgeS003G018082P03AtanShifted.lo = N3.frac (2480650872452304577122534793241772846840298473819645653700516564935829763011427112748706223948526687328241089612840589624617657084546561156384174812810182514210580988325159649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G018082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ff69f6b6572a9ee7 : q11EdgeS003G018082P03AtanShifted.hi = N3.frac (2480650872465722517109216216500794527916688599632820460374148001437079944930245187337758125050923430957412394747536696043129509120348369457110921890537124529813398247577066783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G018082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082P03AtanShifted_exact : atanS q11EdgeS003G018082P03AtanReduced = q11EdgeS003G018082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G018082P03AtanReduced q11EdgeS003G018082P03AtanRatio q11EdgeS003G018082P03AtanIndex q11EdgeS003G018082P03AtanSeries q11EdgeS003G018082P03AtanShifted
    q11EdgeS003G018082P03AtanIndex_exact q11EdgeS003G018082P03AtanRatio_exact q11EdgeS003G018082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G018082P03AtanSeries.lo = N3.frac (-11865230660968858497111194927312658860993955827406401445196566786717060251877129346742367804449401300758750881149539475877032585931679003228964368210325488059471) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f4fbf06f58c36ff0
  have hBridge9 : q11EdgeS003G018082P03AtanSeries.hi = N3.frac (-11865230660828161199025675137160722993041747023254266941842370928204666336486237139458483734642081039149592275633943651467010060675379089071818032722026664770481) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d9bb198f62736a12
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-11865230660968858497111194927312658860993955827406401445196566786717060251877129346742367804449401300758750881149539475877032585931679003228964368210325488059471 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2480650872452304577122534793241772846840298473819645653700516564935829763011427112748706223948526687328241089612840589624617657084546561156384174812810182514210580988325159649 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G018082P03AtanSeries.lo) = N3.frac (2480650872452304577122534793241772846840298473819645653700516564935829763011427112748706223948526687328241089612840589624617657084546561156384174812810182514210580988325159649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-11865230660828161199025675137160722993041747023254266941842370928204666336486237139458483734642081039149592275633943651467010060675379089071818032722026664770481 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2480650872465722517109216216500794527916688599632820460374148001437079944930245187337758125050923430957412394747536696043129509120348369457110921890537124529813398247577066783 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G018082P03AtanSeries.hi) = N3.frac (2480650872465722517109216216500794527916688599632820460374148001437079944930245187337758125050923430957412394747536696043129509120348369457110921890537124529813398247577066783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G018082P03AtanShifted.lo = N3.frac (2480650872452304577122534793241772846840298473819645653700516564935829763011427112748706223948526687328241089612840589624617657084546561156384174812810182514210580988325159649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f44c94395acc2005
  have hBridge21 : q11EdgeS003G018082P03AtanShifted.hi = N3.frac (2480650872465722517109216216500794527916688599632820460374148001437079944930245187337758125050923430957412394747536696043129509120348369457110921890537124529813398247577066783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ff69f6b6572a9ee7
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (2480650872452304577122534793241772846840298473819645653700516564935829763011427112748706223948526687328241089612840589624617657084546561156384174812810182514210580988325159649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2480650872452304577122534793241772846840298473819645653700516564935829763011427112748706223948526687328241089612840589624617657084546561156384174812810182514210580988325159649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G018082P03AtanSeries.lo) = q11EdgeS003G018082P03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (2480650872465722517109216216500794527916688599632820460374148001437079944930245187337758125050923430957412394747536696043129509120348369457110921890537124529813398247577066783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2480650872465722517109216216500794527916688599632820460374148001437079944930245187337758125050923430957412394747536696043129509120348369457110921890537124529813398247577066783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G018082P03AtanSeries.hi) = q11EdgeS003G018082P03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G018082P03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_e7fb22ced6a90f5c : q11EdgeS003G018082P03AtanPositive.lo = N3.frac (20680722105994774412863752411364603929012744214299106097513634325235537209254456465270847822648963920529264431250316398367099706339383725949992850088077819613671521484568945377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G018082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b82b9811ca2ccd0a : q11EdgeS003G018082P03AtanPositive.hi = N3.frac (20680722106008192352924158774589966465356506405059080506093065082218792317894411969697844897180884946820794187039422681165042403718448505950024692826359465394317930506452573471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G018082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082P03AtanPositive_exact : atanP q11EdgeS003G018082P03AtanMagnitude = q11EdgeS003G018082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G018082P03AtanMagnitude q11EdgeS003G018082P03AtanReduced q11EdgeS003G018082P03AtanShifted q11EdgeS003G018082P03AtanPositive
    q11EdgeS003G018082P03AtanReduced_exact q11EdgeS003G018082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G018082P03AtanMagnitude = N3.frac (736695791684043703373) (125122110612500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (125122110612500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 125122110612499999999 rfl
  have hInt7 : (1 : Int) * 125122110612500000000 < (736695791684043703373 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 611573681071543703372 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G018082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G018082P03AtanShifted.lo = N3.frac (2480650872452304577122534793241772846840298473819645653700516564935829763011427112748706223948526687328241089612840589624617657084546561156384174812810182514210580988325159649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f44c94395acc2005
  have hBridge24 : q11EdgeS003G018082P03AtanShifted.hi = N3.frac (2480650872465722517109216216500794527916688599632820460374148001437079944930245187337758125050923430957412394747536696043129509120348369457110921890537124529813398247577066783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ff69f6b6572a9ee7
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2480650872465722517109216216500794527916688599632820460374148001437079944930245187337758125050923430957412394747536696043129509120348369457110921890537124529813398247577066783 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (20680722105994774412863752411364603929012744214299106097513634325235537209254456465270847822648963920529264431250316398367099706339383725949992850088077819613671521484568945377 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G018082P03AtanShifted.hi) = N3.frac (20680722105994774412863752411364603929012744214299106097513634325235537209254456465270847822648963920529264431250316398367099706339383725949992850088077819613671521484568945377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2480650872452304577122534793241772846840298473819645653700516564935829763011427112748706223948526687328241089612840589624617657084546561156384174812810182514210580988325159649 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (20680722106008192352924158774589966465356506405059080506093065082218792317894411969697844897180884946820794187039422681165042403718448505950024692826359465394317930506452573471 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G018082P03AtanShifted.lo) = N3.frac (20680722106008192352924158774589966465356506405059080506093065082218792317894411969697844897180884946820794187039422681165042403718448505950024692826359465394317930506452573471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G018082P03AtanPositive.lo = N3.frac (20680722105994774412863752411364603929012744214299106097513634325235537209254456465270847822648963920529264431250316398367099706339383725949992850088077819613671521484568945377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e7fb22ced6a90f5c
  have hBridge46 : q11EdgeS003G018082P03AtanPositive.hi = N3.frac (20680722106008192352924158774589966465356506405059080506093065082218792317894411969697844897180884946820794187039422681165042403718448505950024692826359465394317930506452573471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b82b9811ca2ccd0a
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (20680722105994774412863752411364603929012744214299106097513634325235537209254456465270847822648963920529264431250316398367099706339383725949992850088077819613671521484568945377 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (20680722105994774412863752411364603929012744214299106097513634325235537209254456465270847822648963920529264431250316398367099706339383725949992850088077819613671521484568945377 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G018082P03AtanShifted.hi) = q11EdgeS003G018082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (20680722106008192352924158774589966465356506405059080506093065082218792317894411969697844897180884946820794187039422681165042403718448505950024692826359465394317930506452573471 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (20680722106008192352924158774589966465356506405059080506093065082218792317894411969697844897180884946820794187039422681165042403718448505950024692826359465394317930506452573471 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G018082P03AtanShifted.lo) = q11EdgeS003G018082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G018082P03AtanValue_exact : atanI q11EdgeS003G018082P03AtanArgument = q11EdgeS003G018082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G018082P03AtanArgument q11EdgeS003G018082P03AtanMagnitude q11EdgeS003G018082P03AtanPositive q11EdgeS003G018082P03AtanValue
    q11EdgeS003G018082P03AtanMagnitude_exact q11EdgeS003G018082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G018082P03AtanArgument = N3.frac (736695791684043703373) (125122110612500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (125122110612500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 125122110612499999999 rfl
  have hInt7 : (0 : Int) * 125122110612500000000 ≤ (736695791684043703373 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 736695791684043703373 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G018082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G018082P03AtanPositive.lo = N3.frac (20680722105994774412863752411364603929012744214299106097513634325235537209254456465270847822648963920529264431250316398367099706339383725949992850088077819613671521484568945377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e7fb22ced6a90f5c
  have hBridge10 : q11EdgeS003G018082P03AtanPositive.hi = N3.frac (20680722106008192352924158774589966465356506405059080506093065082218792317894411969697844897180884946820794187039422681165042403718448505950024692826359465394317930506452573471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b82b9811ca2ccd0a
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1542130413176 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (20680722105994774412863752411364603929012744214299106097513634325235537209254456465270847822648963920529264431250316398367099706339383725949992850088077819613671521484568945377 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 11617489173399393901265518245802918621876896751889541559532706807731971666506940140193103182881182862957807149443065902621394308569132464238796180641000259272957197164899991552 rfl
  have hInt13 : (20680722105994774412863752411364603929012744214299106097513634325235537209254456465270847822648963920529264431250316398367099706339383725949992850088077819613671521484568945377 : Int) * 1099511627776 < ((1542130413176 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3127498819868777152208894743557001759282967344511443784694779159857063019397916392278586948000852412928361919209528437239624823541808288769922171885343932727042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS003G018082P03AtanPositive.lo) = N3.frac (1542130413176) 1099511627776 := root129_rdn_cert (1542130413176 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1542130413178 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (20680722106008192352924158774589966465356506405059080506093065082218792317894411969697844897180884946820794187039422681165042403718448505950024692826359465394317930506452573471 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 11625682297349423045737773119500924107060321140761367617443924515928135165340811185903893942079522095891646448225034461988060338844532452230975329537431488413317128443444330495 rfl
  have hInt17 : (20680722106008192352924158774589966465356506405059080506093065082218792317894411969697844897180884946820794187039422681165042403718448505950024692826359465394317930506452573471 : Int) * 1099511627776 ≤ (1542130413178 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3119305695918748007736639869858996274099542955639617726783561451660899520564045346567796188802513179994522620427559877872958793266408300777743022988912703586682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS003G018082P03AtanPositive.hi) = N3.frac (1542130413178) 1099511627776 := root129_rup_cert (1542130413178 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G018082P03AtanValue.lo = N3.frac (192766301647) (137438953472) := rfl
  have hBridge20 : q11EdgeS003G018082P03AtanValue.hi = N3.frac (771065206589) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1542130413176 : Int) * 137438953472 = (192766301647 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G018082P03AtanPositive.lo) = q11EdgeS003G018082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1542130413178 : Int) * 549755813888 = (771065206589 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G018082P03AtanPositive.hi) = q11EdgeS003G018082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G018082P03 : EV := ⟨⟨((-186077196959 : Rat) / 549755813888), ((-372154393907 : Rat) / 1099511627776)⟩, ⟨((1246973887901 : Rat) / 2199023255552), ((155871735989 : Rat) / 274877906944)⟩, ⟨((192766301647 : Rat) / 137438953472), ((771065206589 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G018082P03AtU_exact : edge q11EdgeS003G018082P03U q11EdgeS003G018082Y = q11EdgeS003G018082P03 := by
  refine q11Edge082_exact q11EdgeS003G018082P03U q11EdgeS003G018082Y q11EdgeS003G018082P03LogArgument q11EdgeS003G018082P03AtanArgument q11EdgeS003G018082P03LogValue q11EdgeS003G018082P03AtanValue q11EdgeS003G018082P03
    q11EdgeS003G018082P03LogArgument_exact q11EdgeS003G018082P03AtanArgument_exact q11EdgeS003G018082P03LogValue_exact q11EdgeS003G018082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G018082P03U = N3.frac (2210087375052131110119) (1271494614225837061250) := rfl
  have hBridge5 : q11EdgeS003G018082Y = N3.frac (300293065470000000) (1017195691380669649) := rfl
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
  have hInt17 : 0 < (1271494614225837061250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1271494614225837061249 rfl
  have hInt18 : (0 : Int) * 1271494614225837061250 ≤ (2210087375052131110119 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2210087375052131110119 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G018082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1017195691380669649 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1017195691380669648 rfl
  have hInt22 : (0 : Int) * 1017195691380669649 ≤ (300293065470000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 300293065470000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G018082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G018082P03LogValue.lo = N3.frac (1246973887901) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G018082P03LogValue.hi = N3.frac (155871735989) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1246973887901 : Int) * (2199023255552 : Int) = (1246973887901 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082P03LogValue.lo) = N3.frac (1246973887901) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (155871735989 : Int) * (274877906944 : Int) = (155871735989 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082P03LogValue.hi) = N3.frac (155871735989) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G018082P03AtanValue.lo = N3.frac (192766301647) (137438953472) := rfl
  have hBridge37 : q11EdgeS003G018082P03AtanValue.hi = N3.frac (771065206589) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1246973887901 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-952049367651 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082P03LogValue.lo) - (1 : Rat)) = N3.frac (-952049367651) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1271494614225837061250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2796046225991734546582271426560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2210087375052131110119 : Int) * (-952049367651 : Int) * (2796046225991734546582271426560000 : Int) = (-2104112287871839896548738597360469 : Int) * 1271494614225837061250 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G018082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082P03LogValue.lo) - (1 : Rat))) = N3.frac (-2104112287871839896548738597360469) (2796046225991734546582271426560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1017195691380669649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1092205557028021307258699776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (300293065470000000 : Int) * (192766301647 : Int) * (1092205557028021307258699776 : Int) = (452237372194471404914765625 : Int) * 1017195691380669649 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS003G018082Y * q11EdgeS003G018082P03AtanValue.lo) = N3.frac (452237372194471404914765625) (1092205557028021307258699776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2796046225991734546582271426560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1092205557028021307258699776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2796046225991734546582271426560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2104112287871839896548738597360469 : Int) * 1092205557028021307258699776 + (452237372194471404914765625 : Int) * 2796046225991734546582271426560000) * (2796046225991734546582271426560000 : Int) = (-946384615053993099966938597360469 : Int) * 2796046225991734546582271426560000 * 1092205557028021307258699776 := rfl
  have hBridge57 : ((q11EdgeS003G018082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G018082Y * q11EdgeS003G018082P03AtanValue.lo)) = N3.frac (-946384615053993099966938597360469) (2796046225991734546582271426560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((155871735989 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-119006170955 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082P03LogValue.hi) - (1 : Rat)) = N3.frac (-119006170955) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1271494614225837061250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (69901155649793363664556785664000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2210087375052131110119 : Int) * (-119006170955 : Int) * (69901155649793363664556785664000 : Int) = (-52602807196188223385579128878729 : Int) * 1271494614225837061250 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS003G018082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082P03LogValue.hi) - (1 : Rat))) = N3.frac (-52602807196188223385579128878729) (69901155649793363664556785664000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1017195691380669649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4368822228112085229034799104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (300293065470000000 : Int) * (771065206589 : Int) * (4368822228112085229034799104 : Int) = (1808949488780231659233046875 : Int) * 1017195691380669649 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G018082Y * q11EdgeS003G018082P03AtanValue.hi) = N3.frac (1808949488780231659233046875) (4368822228112085229034799104) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (69901155649793363664556785664000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4368822228112085229034799104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (69901155649793363664556785664000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-52602807196188223385579128878729 : Int) * 4368822228112085229034799104 + (1808949488780231659233046875 : Int) * 69901155649793363664556785664000) * (69901155649793363664556785664000 : Int) = (-23659615375704516837850378878729 : Int) * 69901155649793363664556785664000 * 4368822228112085229034799104 := rfl
  have hBridge77 : ((q11EdgeS003G018082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G018082Y * q11EdgeS003G018082P03AtanValue.hi)) = N3.frac (-23659615375704516837850378878729) (69901155649793363664556785664000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2796046225991734546582271426560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-372154393918 : Int) * 2796046225991734546582271426560000 ≤ (-946384615053993099966938597360469 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 486121187546812107954520437293056 rfl
  have hInt80 : (-946384615053993099966938597360469 : Int) * 1099511627776 < ((-372154393918 : Int)+1) * 2796046225991734546582271426560000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2309925038444922438627750989266943 rfl
  have hBridge81 : (rdn ((q11EdgeS003G018082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G018082Y * q11EdgeS003G018082P03AtanValue.lo))) = N3.frac (-372154393918) 1099511627776 := root129_rdn_cert (-372154393918 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (69901155649793363664556785664000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-372154393907 : Int)-1) * 69901155649793363664556785664000 < (-23659615375704516837850378878729 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22668048843290060544930842935295 rfl
  have hInt84 : (-23659615375704516837850378878729 : Int) * 1099511627776 ≤ (-372154393907 : Int) * 69901155649793363664556785664000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47233106806503303119625942728704 rfl
  have hBridge85 : (rup ((q11EdgeS003G018082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G018082Y * q11EdgeS003G018082P03AtanValue.hi))) = N3.frac (-372154393907) 1099511627776 := root129_rup_cert (-372154393907 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G018082P03.g.lo = N3.frac (-186077196959) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-372154393918 : Int) * 549755813888 = (-186077196959 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G018082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G018082Y * q11EdgeS003G018082P03AtanValue.lo))) = q11EdgeS003G018082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G018082P03.g.hi = N3.frac (-372154393907) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-372154393907 : Int) * 1099511627776 = (-372154393907 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G018082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G018082Y * q11EdgeS003G018082P03AtanValue.hi))) = q11EdgeS003G018082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G018082P03.l.lo = N3.frac (1246973887901) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1246973887901 : Int) * 2199023255552 = (1246973887901 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082P03LogValue.lo) = q11EdgeS003G018082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G018082P03.l.hi = N3.frac (155871735989) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (155871735989 : Int) * 274877906944 = (155871735989 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082P03LogValue.hi) = q11EdgeS003G018082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G018082P03.a.lo = N3.frac (192766301647) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (192766301647 : Int) * 137438953472 = (192766301647 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS003G018082P03AtanValue.lo = q11EdgeS003G018082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G018082P03.a.hi = N3.frac (771065206589) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (771065206589 : Int) * 549755813888 = (771065206589 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G018082P03AtanValue.hi = q11EdgeS003G018082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G018082P03_exact : edge (q11EdgeS003G018082X - pinnedEdge 3) q11EdgeS003G018082Y = q11EdgeS003G018082P03 := by
  rw [q11EdgeS003G018082P03U_exact]
  exact q11EdgeS003G018082P03AtU_exact

end Li2Lean.P0.Q11Data
end
