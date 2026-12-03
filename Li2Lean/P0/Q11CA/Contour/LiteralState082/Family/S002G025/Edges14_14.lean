/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G025.Coordinates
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
def q11EdgeS002G025082E0U : Rat := ((12027061178291555287001 : Rat) / 5032881635875131245000)
def q11EdgeS002G025082E0LogArgument : Rat := ((145512373519831733040668254779734235479574001 : Rat) / 25329897560729137168116225845975250025000000)
def q11EdgeS002G025082E0AtanArgument : Rat := ((12027061178291555287001 : Rat) / 928532677650000000000)
theorem q11EdgeS002G025082E0U_exact : q11EdgeS002G025082X = q11EdgeS002G025082E0U := by
  have hBridge1 : q11EdgeS002G025082X = N3.frac (12027061178291555287001) (5032881635875131245000) := rfl
  have hBridge2 : q11EdgeS002G025082E0U = N3.frac (12027061178291555287001) (5032881635875131245000) := rfl
  have hInt3 : (5032881635875131245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5032881635875131245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12027061178291555287001 : Int) * 5032881635875131245000 = (12027061178291555287001 : Int) * 5032881635875131245000 := rfl
  have hBridge6 : q11EdgeS002G025082X = q11EdgeS002G025082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS002G025082E0LogArgument_exact : q11EdgeS002G025082E0U ^ 2 + q11EdgeS002G025082Y ^ 2 = q11EdgeS002G025082E0LogArgument := by
  have hBridge1 : q11EdgeS002G025082E0U = N3.frac (12027061178291555287001) (5032881635875131245000) := rfl
  have hInt2 : (5032881635875131245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5032881635875131245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25329897560729137168116225845975250025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12027061178291555287001 : Int) * (12027061178291555287001 : Int) * (25329897560729137168116225845975250025000000 : Int) = (144650200586367854231145754779734235479574001 : Int) * 5032881635875131245000 * 5032881635875131245000 := rfl
  have hBridge6 : (q11EdgeS002G025082E0U * q11EdgeS002G025082E0U) = N3.frac (144650200586367854231145754779734235479574001) (25329897560729137168116225845975250025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082E0U ^ 2) = (q11EdgeS002G025082E0U * q11EdgeS002G025082E0U) := pow_two q11EdgeS002G025082E0U
  have hBridge8 : (q11EdgeS002G025082E0U ^ 2) = N3.frac (144650200586367854231145754779734235479574001) (25329897560729137168116225845975250025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082Y = N3.frac (810945570000000) (4395529812991381) := rfl
  have hInt10 : (4395529812991381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4395529812991381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19320682336896044826083580287161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (810945570000000 : Int) * (810945570000000 : Int) * (19320682336896044826083580287161 : Int) = (657632717502624900000000000000 : Int) * 4395529812991381 * 4395529812991381 := rfl
  have hBridge14 : (q11EdgeS002G025082Y * q11EdgeS002G025082Y) = N3.frac (657632717502624900000000000000) (19320682336896044826083580287161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G025082Y ^ 2) = (q11EdgeS002G025082Y * q11EdgeS002G025082Y) := pow_two q11EdgeS002G025082Y
  have hBridge16 : (q11EdgeS002G025082Y ^ 2) = N3.frac (657632717502624900000000000000) (19320682336896044826083580287161) := hBridge15.trans hBridge14
  have hInt17 : (25329897560729137168116225845975250025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19320682336896044826083580287161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25329897560729137168116225845975250025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((144650200586367854231145754779734235479574001 : Int) * 19320682336896044826083580287161 + (657632717502624900000000000000 : Int) * 25329897560729137168116225845975250025000000) * (25329897560729137168116225845975250025000000 : Int) = (145512373519831733040668254779734235479574001 : Int) * 25329897560729137168116225845975250025000000 * 19320682336896044826083580287161 := rfl
  have hBridge21 : ((q11EdgeS002G025082E0U ^ 2) + (q11EdgeS002G025082Y ^ 2)) = N3.frac (145512373519831733040668254779734235479574001) (25329897560729137168116225845975250025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G025082E0LogArgument = N3.frac (145512373519831733040668254779734235479574001) (25329897560729137168116225845975250025000000) := rfl
  have hInt23 : (25329897560729137168116225845975250025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25329897560729137168116225845975250025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (145512373519831733040668254779734235479574001 : Int) * 25329897560729137168116225845975250025000000 = (145512373519831733040668254779734235479574001 : Int) * 25329897560729137168116225845975250025000000 := rfl
  have hBridge26 : ((q11EdgeS002G025082E0U ^ 2) + (q11EdgeS002G025082Y ^ 2)) = q11EdgeS002G025082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G025082E0AtanArgument_exact : q11EdgeS002G025082E0U / q11EdgeS002G025082Y = q11EdgeS002G025082E0AtanArgument := by
  have hBridge1 : q11EdgeS002G025082E0U = N3.frac (12027061178291555287001) (5032881635875131245000) := rfl
  have hBridge2 : q11EdgeS002G025082Y = N3.frac (810945570000000) (4395529812991381) := rfl
  have hInt3 : (5032881635875131245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4395529812991381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (928532677650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (810945570000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12027061178291555287001 : Int) * 4395529812991381 * (928532677650000000000 : Int) = (12027061178291555287001 : Int) * 5032881635875131245000 * (810945570000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G025082E0U / q11EdgeS002G025082Y) = N3.frac (12027061178291555287001) (928532677650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G025082E0AtanArgument = N3.frac (12027061178291555287001) (928532677650000000000) := rfl
  have hInt10 : (928532677650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (928532677650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12027061178291555287001 : Int) * 928532677650000000000 = (12027061178291555287001 : Int) * 928532677650000000000 := rfl
  have hBridge13 : (q11EdgeS002G025082E0U / q11EdgeS002G025082Y) = q11EdgeS002G025082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G025082E0LogK : Int := 3
def q11EdgeS002G025082E0LogDown : Rat := ((789543987923 : Rat) / 1099511627776)
def q11EdgeS002G025082E0LogUp : Rat := ((197385996981 : Rat) / 274877906944)
def q11EdgeS002G025082E0LogY : Rat := ((-309967639853 : Rat) / 1889055615699)
theorem q11EdgeS002G025082E0LogK_exact : logRed q11EdgeS002G025082E0LogArgument = q11EdgeS002G025082E0LogK := by
  have hBridge1 : q11EdgeS002G025082E0LogArgument = N3.frac (145512373519831733040668254779734235479574001) (25329897560729137168116225845975250025000000) := rfl
  have hInt2 : (25329897560729137168116225845975250025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (211417769288878234286056209868564496426001 : Int) * 145512373519831733040668254779734235479574001 + (-1214529247097646034389277341889020719872100 : Int) * 25329897560729137168116225845975250025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G025082E0LogArgument.num = (145512373519831733040668254779734235479574001 : Int) ∧ q11EdgeS002G025082E0LogArgument.den = (25329897560729137168116225845975250025000000 : Nat) := N3.canonical hInt2 (211417769288878234286056209868564496426001) (-1214529247097646034389277341889020719872100) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 145512373519831733040668254779734235479574001 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (145512373519831733040668254779734235479574001 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 145512373519831733040668254779734235479574001 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25329897560729137168116225845975250025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25329897560729137168116225845975250025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25329897560729137168116225845975250025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (25329897560729137168116225845975250025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (101319590242916548672464903383901000100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (145512373519831733040668254779734235479574001 : Int) * 1 * (101319590242916548672464903383901000100000000 : Int) = (145512373519831733040668254779734235479574001 : Int) * 25329897560729137168116225845975250025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G025082E0LogArgument / pow2z (2 : Int)) = N3.frac (145512373519831733040668254779734235479574001) (101319590242916548672464903383901000100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (101319590242916548672464903383901000100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101319590242916548672464903383901000099999999 rfl
  have hInt41 : (4 : Int) * 101319590242916548672464903383901000100000000 < (145512373519831733040668254779734235479574001 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31258759587829004432145150803598706038722002 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G025082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G025082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G025082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 145512373519831733040668254779734235479574001 : Int) - (Nat.log2 25329897560729137168116225845975250025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G025082E0LogArgument (2) he hBridge42
theorem q11EdgeS002G025082E0LogDown_exact : rdn (q11EdgeS002G025082E0LogArgument / pow2z q11EdgeS002G025082E0LogK) = q11EdgeS002G025082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G025082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G025082E0LogK]
  have hBridge8 : pow2z q11EdgeS002G025082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082E0LogArgument = N3.frac (145512373519831733040668254779734235479574001) (25329897560729137168116225845975250025000000) := rfl
  have hInt10 : (25329897560729137168116225845975250025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (202639180485833097344929806767802000200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (145512373519831733040668254779734235479574001 : Int) * 1 * (202639180485833097344929806767802000200000000 : Int) = (145512373519831733040668254779734235479574001 : Int) * 25329897560729137168116225845975250025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G025082E0LogArgument / pow2z q11EdgeS002G025082E0LogK) = N3.frac (145512373519831733040668254779734235479574001) (202639180485833097344929806767802000200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (202639180485833097344929806767802000200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (789543987923 : Int) * 202639180485833097344929806767802000200000000 ≤ (145512373519831733040668254779734235479574001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 106283130465292099714495477657258253959051776 rfl
  have hInt18 : (145512373519831733040668254779734235479574001 : Int) * 1099511627776 < ((789543987923 : Int)+1) * 202639180485833097344929806767802000200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 96356050020540997630434329110543746240948223 rfl
  have hBridge19 : (rdn (q11EdgeS002G025082E0LogArgument / pow2z q11EdgeS002G025082E0LogK)) = N3.frac (789543987923) 1099511627776 := root129_rdn_cert (789543987923 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G025082E0LogDown = N3.frac (789543987923) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (789543987923 : Int) * 1099511627776 = (789543987923 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G025082E0LogArgument / pow2z q11EdgeS002G025082E0LogK)) = q11EdgeS002G025082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G025082E0LogUp_exact : rup (q11EdgeS002G025082E0LogArgument / pow2z q11EdgeS002G025082E0LogK) = q11EdgeS002G025082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G025082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G025082E0LogK]
  have hBridge8 : pow2z q11EdgeS002G025082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082E0LogArgument = N3.frac (145512373519831733040668254779734235479574001) (25329897560729137168116225845975250025000000) := rfl
  have hInt10 : (25329897560729137168116225845975250025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (202639180485833097344929806767802000200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (145512373519831733040668254779734235479574001 : Int) * 1 * (202639180485833097344929806767802000200000000 : Int) = (145512373519831733040668254779734235479574001 : Int) * 25329897560729137168116225845975250025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G025082E0LogArgument / pow2z q11EdgeS002G025082E0LogK) = N3.frac (145512373519831733040668254779734235479574001) (202639180485833097344929806767802000200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (202639180485833097344929806767802000200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((789543987924 : Int)-1) * 202639180485833097344929806767802000200000000 < (145512373519831733040668254779734235479574001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 106283130465292099714495477657258253959051775 rfl
  have hInt18 : (145512373519831733040668254779734235479574001 : Int) * 1099511627776 ≤ (789543987924 : Int) * 202639180485833097344929806767802000200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 96356050020540997630434329110543746240948224 rfl
  have hBridge19 : (rup (q11EdgeS002G025082E0LogArgument / pow2z q11EdgeS002G025082E0LogK)) = N3.frac (789543987924) 1099511627776 := root129_rup_cert (789543987924 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G025082E0LogUp = N3.frac (197385996981) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (789543987924 : Int) * 274877906944 = (197385996981 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G025082E0LogArgument / pow2z q11EdgeS002G025082E0LogK)) = q11EdgeS002G025082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G025082E0LogY_exact : logCoordinate q11EdgeS002G025082E0LogDown = q11EdgeS002G025082E0LogY := by
  have hBridge1 : q11EdgeS002G025082E0LogDown = N3.frac (789543987923) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((789543987923 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-309967639853 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G025082E0LogDown - (1 : Rat)) = N3.frac (-309967639853) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((789543987923 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1889055615699 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G025082E0LogDown + (1 : Rat)) = N3.frac (1889055615699) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1889055615699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1889055615699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-309967639853 : Int) * 1099511627776 * (1889055615699 : Int) = (-309967639853 : Int) * 1099511627776 * (1889055615699 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G025082E0LogDown - (1 : Rat)) / (q11EdgeS002G025082E0LogDown + (1 : Rat))) = N3.frac (-309967639853) (1889055615699) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G025082E0LogDown = ((q11EdgeS002G025082E0LogDown - (1 : Rat)) / (q11EdgeS002G025082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G025082E0LogDown = N3.frac (-309967639853) (1889055615699) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G025082E0LogY = N3.frac (-309967639853) (1889055615699) := rfl
  have hInt23 : (1889055615699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1889055615699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-309967639853 : Int) * 1889055615699 = (-309967639853 : Int) * 1889055615699 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G025082E0LogDown = q11EdgeS002G025082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G025082E0LogH0 : Rat := ((32118411066209589049464985817380498842291426433150206372141269140947714738647369299479448202689038353070423551728171520579636 : Rat) / 31828057300939424344319625158153458574084294764167163918605032678462368078766903214245221306100804531425251752538044674115055)
def q11EdgeS002G025082E0LogH1 : Rat := ((3022002012609697916891074760593724953385038839684632373867895783417738269259432566264029501479718909 : Rat) / 8919091984278299907077406521961766941659872968126605817775285484623996272836798937358185143283692055)
def q11EdgeS002G025082E0LogH2 : Rat := ((509693827112412432935630992713330988232734540852165372869840046836743416736 : Rat) / 2499373463854781011699067338034110220581082139425149700262753578033201069055)
def q11EdgeS002G025082E0LogH3 : Rat := ((20439510205321813811833443218795624645648054804065 : Rat) / 140078557835995226937847007109923216397521069249211)
def q11EdgeS002G025082E0LogH4 : Rat := ((4457617972338617750288788 : Rat) / 39253842311243207727844611)
def q11EdgeS002G025082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G025082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G025082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G025082E0LogP1 : Rat := ((96079937756039113861609 : Rat) / 3568531119203927975258601)
def q11EdgeS002G025082E0LogP2 : Rat := ((9231354439204350430313580565912977968004068881 : Rat) / 12734414348726838812531546100902110581592824477201)
def q11EdgeS002G025082E0LogP3 : Rat := ((886947959922689349428939303101212203467158689764194148216160337489529 : Rat) / 45443153888268745667255769782438367646928766171366358186595519600603655801)
def q11EdgeS002G025082E0LogP4 : Rat := ((85217904782217867225015423336619148052353376021364844473076002114066634151414844171792592161 : Rat) / 162165308805059998310498300399304853484724963056847378505005190629527204960669071588330638968794401)
def q11EdgeS002G025082E0LogP5 : Rat := ((8187730987175560619944814929265083970479140067828056414976226504530864324577590701120674499137257326387236732247049 : Rat) / 578691950926171351714902275602790155892441722984857525792818775972043055977580058440822205565469173298640940955237175893001)
def q11EdgeS002G025082E0LogP6 : Rat := ((786676683611020552385426696390604322444109510831822363787406702246905721084819153594779488461910438963408671660093437656171076462184641841 : Rat) / 2065080235312874817971746601992162790640433849579678742050773221687772062817359530163378513543668447160258999823357259225148611694662799526080951601)
theorem q11EdgeS002G025082E0LogH6_exact : hsum (q11EdgeS002G025082E0LogY ^ 2) 6 0 = q11EdgeS002G025082E0LogH6 := by
  have hBridge1 : q11EdgeS002G025082E0LogY = N3.frac (-309967639853) (1889055615699) := rfl
  have hInt2 : (1889055615699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1889055615699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3568531119203927975258601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-309967639853 : Int) * (-309967639853 : Int) * (3568531119203927975258601 : Int) = (96079937756039113861609 : Int) * 1889055615699 * 1889055615699 := rfl
  have hBridge6 : (q11EdgeS002G025082E0LogY * q11EdgeS002G025082E0LogY) = N3.frac (96079937756039113861609) (3568531119203927975258601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082E0LogY ^ 2) = (q11EdgeS002G025082E0LogY * q11EdgeS002G025082E0LogY) := pow_two q11EdgeS002G025082E0LogY
  have hBridge8 : (q11EdgeS002G025082E0LogY ^ 2) = N3.frac (96079937756039113861609) (3568531119203927975258601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G025082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G025082E0LogH5_exact : hsum (q11EdgeS002G025082E0LogY ^ 2) 5 1 = q11EdgeS002G025082E0LogH5 := by
  have hBridge1 : q11EdgeS002G025082E0LogY = N3.frac (-309967639853) (1889055615699) := rfl
  have hInt2 : (1889055615699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1889055615699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3568531119203927975258601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-309967639853 : Int) * (-309967639853 : Int) * (3568531119203927975258601 : Int) = (96079937756039113861609 : Int) * 1889055615699 * 1889055615699 := rfl
  have hBridge6 : (q11EdgeS002G025082E0LogY * q11EdgeS002G025082E0LogY) = N3.frac (96079937756039113861609) (3568531119203927975258601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082E0LogY ^ 2) = (q11EdgeS002G025082E0LogY * q11EdgeS002G025082E0LogY) := pow_two q11EdgeS002G025082E0LogY
  have hBridge8 : (q11EdgeS002G025082E0LogY ^ 2) = N3.frac (96079937756039113861609) (3568531119203927975258601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G025082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3568531119203927975258601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (96079937756039113861609 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3568531119203927975258601 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G025082E0LogY ^ 2) * q11EdgeS002G025082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G025082E0LogY ^ 2) * q11EdgeS002G025082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G025082E0LogY ^ 2) * q11EdgeS002G025082E0LogH6)) = q11EdgeS002G025082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G025082E0LogY ^ 2) 5 0 q11EdgeS002G025082E0LogH6 q11EdgeS002G025082E0LogH5 q11EdgeS002G025082E0LogH6_exact hBridge32
theorem q11EdgeS002G025082E0LogH4_exact : hsum (q11EdgeS002G025082E0LogY ^ 2) 4 2 = q11EdgeS002G025082E0LogH4 := by
  have hBridge1 : q11EdgeS002G025082E0LogY = N3.frac (-309967639853) (1889055615699) := rfl
  have hInt2 : (1889055615699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1889055615699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3568531119203927975258601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-309967639853 : Int) * (-309967639853 : Int) * (3568531119203927975258601 : Int) = (96079937756039113861609 : Int) * 1889055615699 * 1889055615699 := rfl
  have hBridge6 : (q11EdgeS002G025082E0LogY * q11EdgeS002G025082E0LogY) = N3.frac (96079937756039113861609) (3568531119203927975258601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082E0LogY ^ 2) = (q11EdgeS002G025082E0LogY * q11EdgeS002G025082E0LogY) := pow_two q11EdgeS002G025082E0LogY
  have hBridge8 : (q11EdgeS002G025082E0LogY ^ 2) = N3.frac (96079937756039113861609) (3568531119203927975258601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082E0LogH4 = N3.frac (4457617972338617750288788) (39253842311243207727844611) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G025082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3568531119203927975258601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39253842311243207727844611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (96079937756039113861609 : Int) * (1 : Int) * (39253842311243207727844611 : Int) = (96079937756039113861609 : Int) * 3568531119203927975258601 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G025082E0LogY ^ 2) * q11EdgeS002G025082E0LogH5) = N3.frac (96079937756039113861609) (39253842311243207727844611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39253842311243207727844611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (39253842311243207727844611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39253842311243207727844611 + (96079937756039113861609 : Int) * 9) * (39253842311243207727844611 : Int) = (4457617972338617750288788 : Int) * 9 * 39253842311243207727844611 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G025082E0LogY ^ 2) * q11EdgeS002G025082E0LogH5)) = N3.frac (4457617972338617750288788) (39253842311243207727844611) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (39253842311243207727844611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (39253842311243207727844611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4457617972338617750288788 : Int) * 39253842311243207727844611 = (4457617972338617750288788 : Int) * 39253842311243207727844611 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G025082E0LogY ^ 2) * q11EdgeS002G025082E0LogH5)) = q11EdgeS002G025082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G025082E0LogY ^ 2) 4 1 q11EdgeS002G025082E0LogH5 q11EdgeS002G025082E0LogH4 q11EdgeS002G025082E0LogH5_exact hBridge32
theorem q11EdgeS002G025082E0LogH3_exact : hsum (q11EdgeS002G025082E0LogY ^ 2) 3 3 = q11EdgeS002G025082E0LogH3 := by
  have hBridge1 : q11EdgeS002G025082E0LogY = N3.frac (-309967639853) (1889055615699) := rfl
  have hInt2 : (1889055615699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1889055615699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3568531119203927975258601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-309967639853 : Int) * (-309967639853 : Int) * (3568531119203927975258601 : Int) = (96079937756039113861609 : Int) * 1889055615699 * 1889055615699 := rfl
  have hBridge6 : (q11EdgeS002G025082E0LogY * q11EdgeS002G025082E0LogY) = N3.frac (96079937756039113861609) (3568531119203927975258601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082E0LogY ^ 2) = (q11EdgeS002G025082E0LogY * q11EdgeS002G025082E0LogY) := pow_two q11EdgeS002G025082E0LogY
  have hBridge8 : (q11EdgeS002G025082E0LogY ^ 2) = N3.frac (96079937756039113861609) (3568531119203927975258601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082E0LogH3 = N3.frac (20439510205321813811833443218795624645648054804065) (140078557835995226937847007109923216397521069249211) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G025082E0LogH4 = N3.frac (4457617972338617750288788) (39253842311243207727844611) := rfl
  have hInt19 : (3568531119203927975258601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (39253842311243207727844611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (140078557835995226937847007109923216397521069249211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (96079937756039113861609 : Int) * (4457617972338617750288788 : Int) * (140078557835995226937847007109923216397521069249211 : Int) = (428287657322495677855299345949450874573616339892 : Int) * 3568531119203927975258601 * 39253842311243207727844611 := rfl
  have hBridge23 : ((q11EdgeS002G025082E0LogY ^ 2) * q11EdgeS002G025082E0LogH4) = N3.frac (428287657322495677855299345949450874573616339892) (140078557835995226937847007109923216397521069249211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (140078557835995226937847007109923216397521069249211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (140078557835995226937847007109923216397521069249211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 140078557835995226937847007109923216397521069249211 + (428287657322495677855299345949450874573616339892 : Int) * 7) * (140078557835995226937847007109923216397521069249211 : Int) = (20439510205321813811833443218795624645648054804065 : Int) * 7 * 140078557835995226937847007109923216397521069249211 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G025082E0LogY ^ 2) * q11EdgeS002G025082E0LogH4)) = N3.frac (20439510205321813811833443218795624645648054804065) (140078557835995226937847007109923216397521069249211) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (140078557835995226937847007109923216397521069249211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (140078557835995226937847007109923216397521069249211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (20439510205321813811833443218795624645648054804065 : Int) * 140078557835995226937847007109923216397521069249211 = (20439510205321813811833443218795624645648054804065 : Int) * 140078557835995226937847007109923216397521069249211 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G025082E0LogY ^ 2) * q11EdgeS002G025082E0LogH4)) = q11EdgeS002G025082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G025082E0LogY ^ 2) 3 2 q11EdgeS002G025082E0LogH4 q11EdgeS002G025082E0LogH3 q11EdgeS002G025082E0LogH4_exact hBridge32
theorem q11EdgeS002G025082E0LogH2_exact : hsum (q11EdgeS002G025082E0LogY ^ 2) 2 4 = q11EdgeS002G025082E0LogH2 := by
  have hBridge1 : q11EdgeS002G025082E0LogY = N3.frac (-309967639853) (1889055615699) := rfl
  have hInt2 : (1889055615699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1889055615699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3568531119203927975258601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-309967639853 : Int) * (-309967639853 : Int) * (3568531119203927975258601 : Int) = (96079937756039113861609 : Int) * 1889055615699 * 1889055615699 := rfl
  have hBridge6 : (q11EdgeS002G025082E0LogY * q11EdgeS002G025082E0LogY) = N3.frac (96079937756039113861609) (3568531119203927975258601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082E0LogY ^ 2) = (q11EdgeS002G025082E0LogY * q11EdgeS002G025082E0LogY) := pow_two q11EdgeS002G025082E0LogY
  have hBridge8 : (q11EdgeS002G025082E0LogY ^ 2) = N3.frac (96079937756039113861609) (3568531119203927975258601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082E0LogH2 = N3.frac (509693827112412432935630992713330988232734540852165372869840046836743416736) (2499373463854781011699067338034110220581082139425149700262753578033201069055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G025082E0LogH3 = N3.frac (20439510205321813811833443218795624645648054804065) (140078557835995226937847007109923216397521069249211) := rfl
  have hInt19 : (3568531119203927975258601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (140078557835995226937847007109923216397521069249211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (499874692770956202339813467606822044116216427885029940052550715606640213811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (96079937756039113861609 : Int) * (20439510205321813811833443218795624645648054804065 : Int) * (499874692770956202339813467606822044116216427885029940052550715606640213811 : Int) = (1963826868291246119163505021301788823303622593427086563457866246020640585 : Int) * 3568531119203927975258601 * 140078557835995226937847007109923216397521069249211 := rfl
  have hBridge23 : ((q11EdgeS002G025082E0LogY ^ 2) * q11EdgeS002G025082E0LogH3) = N3.frac (1963826868291246119163505021301788823303622593427086563457866246020640585) (499874692770956202339813467606822044116216427885029940052550715606640213811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (499874692770956202339813467606822044116216427885029940052550715606640213811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2499373463854781011699067338034110220581082139425149700262753578033201069055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 499874692770956202339813467606822044116216427885029940052550715606640213811 + (1963826868291246119163505021301788823303622593427086563457866246020640585 : Int) * 5) * (2499373463854781011699067338034110220581082139425149700262753578033201069055 : Int) = (509693827112412432935630992713330988232734540852165372869840046836743416736 : Int) * 5 * 499874692770956202339813467606822044116216427885029940052550715606640213811 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G025082E0LogY ^ 2) * q11EdgeS002G025082E0LogH3)) = N3.frac (509693827112412432935630992713330988232734540852165372869840046836743416736) (2499373463854781011699067338034110220581082139425149700262753578033201069055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2499373463854781011699067338034110220581082139425149700262753578033201069055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2499373463854781011699067338034110220581082139425149700262753578033201069055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (509693827112412432935630992713330988232734540852165372869840046836743416736 : Int) * 2499373463854781011699067338034110220581082139425149700262753578033201069055 = (509693827112412432935630992713330988232734540852165372869840046836743416736 : Int) * 2499373463854781011699067338034110220581082139425149700262753578033201069055 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G025082E0LogY ^ 2) * q11EdgeS002G025082E0LogH3)) = q11EdgeS002G025082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G025082E0LogY ^ 2) 2 3 q11EdgeS002G025082E0LogH3 q11EdgeS002G025082E0LogH2 q11EdgeS002G025082E0LogH3_exact hBridge32
theorem q11EdgeS002G025082E0LogH1_exact : hsum (q11EdgeS002G025082E0LogY ^ 2) 1 5 = q11EdgeS002G025082E0LogH1 := by
  have hBridge1 : q11EdgeS002G025082E0LogY = N3.frac (-309967639853) (1889055615699) := rfl
  have hInt2 : (1889055615699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1889055615699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3568531119203927975258601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-309967639853 : Int) * (-309967639853 : Int) * (3568531119203927975258601 : Int) = (96079937756039113861609 : Int) * 1889055615699 * 1889055615699 := rfl
  have hBridge6 : (q11EdgeS002G025082E0LogY * q11EdgeS002G025082E0LogY) = N3.frac (96079937756039113861609) (3568531119203927975258601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082E0LogY ^ 2) = (q11EdgeS002G025082E0LogY * q11EdgeS002G025082E0LogY) := pow_two q11EdgeS002G025082E0LogY
  have hBridge8 : (q11EdgeS002G025082E0LogY ^ 2) = N3.frac (96079937756039113861609) (3568531119203927975258601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082E0LogH1 = N3.frac (3022002012609697916891074760593724953385038839684632373867895783417738269259432566264029501479718909) (8919091984278299907077406521961766941659872968126605817775285484623996272836798937358185143283692055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G025082E0LogH2 = N3.frac (509693827112412432935630992713330988232734540852165372869840046836743416736) (2499373463854781011699067338034110220581082139425149700262753578033201069055) := rfl
  have hInt19 : (3568531119203927975258601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2499373463854781011699067338034110220581082139425149700262753578033201069055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8919091984278299907077406521961766941659872968126605817775285484623996272836798937358185143283692055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (96079937756039113861609 : Int) * (509693827112412432935630992713330988232734540852165372869840046836743416736 : Int) * (8919091984278299907077406521961766941659872968126605817775285484623996272836798937358185143283692055 : Int) = (48971351183597947865272586606469306165081183642430434609467288543072844980499587144634453718488224 : Int) * 3568531119203927975258601 * 2499373463854781011699067338034110220581082139425149700262753578033201069055 := rfl
  have hBridge23 : ((q11EdgeS002G025082E0LogY ^ 2) * q11EdgeS002G025082E0LogH2) = N3.frac (48971351183597947865272586606469306165081183642430434609467288543072844980499587144634453718488224) (8919091984278299907077406521961766941659872968126605817775285484623996272836798937358185143283692055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8919091984278299907077406521961766941659872968126605817775285484623996272836798937358185143283692055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8919091984278299907077406521961766941659872968126605817775285484623996272836798937358185143283692055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8919091984278299907077406521961766941659872968126605817775285484623996272836798937358185143283692055 + (48971351183597947865272586606469306165081183642430434609467288543072844980499587144634453718488224 : Int) * 3) * (8919091984278299907077406521961766941659872968126605817775285484623996272836798937358185143283692055 : Int) = (3022002012609697916891074760593724953385038839684632373867895783417738269259432566264029501479718909 : Int) * 3 * 8919091984278299907077406521961766941659872968126605817775285484623996272836798937358185143283692055 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G025082E0LogY ^ 2) * q11EdgeS002G025082E0LogH2)) = N3.frac (3022002012609697916891074760593724953385038839684632373867895783417738269259432566264029501479718909) (8919091984278299907077406521961766941659872968126605817775285484623996272836798937358185143283692055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8919091984278299907077406521961766941659872968126605817775285484623996272836798937358185143283692055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8919091984278299907077406521961766941659872968126605817775285484623996272836798937358185143283692055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3022002012609697916891074760593724953385038839684632373867895783417738269259432566264029501479718909 : Int) * 8919091984278299907077406521961766941659872968126605817775285484623996272836798937358185143283692055 = (3022002012609697916891074760593724953385038839684632373867895783417738269259432566264029501479718909 : Int) * 8919091984278299907077406521961766941659872968126605817775285484623996272836798937358185143283692055 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G025082E0LogY ^ 2) * q11EdgeS002G025082E0LogH2)) = q11EdgeS002G025082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G025082E0LogY ^ 2) 1 4 q11EdgeS002G025082E0LogH2 q11EdgeS002G025082E0LogH1 q11EdgeS002G025082E0LogH2_exact hBridge32
theorem q11EdgeS002G025082E0LogH0_exact : hsum (q11EdgeS002G025082E0LogY ^ 2) 0 6 = q11EdgeS002G025082E0LogH0 := by
  have hBridge1 : q11EdgeS002G025082E0LogY = N3.frac (-309967639853) (1889055615699) := rfl
  have hInt2 : (1889055615699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1889055615699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3568531119203927975258601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-309967639853 : Int) * (-309967639853 : Int) * (3568531119203927975258601 : Int) = (96079937756039113861609 : Int) * 1889055615699 * 1889055615699 := rfl
  have hBridge6 : (q11EdgeS002G025082E0LogY * q11EdgeS002G025082E0LogY) = N3.frac (96079937756039113861609) (3568531119203927975258601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082E0LogY ^ 2) = (q11EdgeS002G025082E0LogY * q11EdgeS002G025082E0LogY) := pow_two q11EdgeS002G025082E0LogY
  have hBridge8 : (q11EdgeS002G025082E0LogY ^ 2) = N3.frac (96079937756039113861609) (3568531119203927975258601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082E0LogH0 = N3.frac (32118411066209589049464985817380498842291426433150206372141269140947714738647369299479448202689038353070423551728171520579636) (31828057300939424344319625158153458574084294764167163918605032678462368078766903214245221306100804531425251752538044674115055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G025082E0LogH1 = N3.frac (3022002012609697916891074760593724953385038839684632373867895783417738269259432566264029501479718909) (8919091984278299907077406521961766941659872968126605817775285484623996272836798937358185143283692055) := rfl
  have hInt19 : (3568531119203927975258601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8919091984278299907077406521961766941659872968126605817775285484623996272836798937358185143283692055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (31828057300939424344319625158153458574084294764167163918605032678462368078766903214245221306100804531425251752538044674115055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (96079937756039113861609 : Int) * (3022002012609697916891074760593724953385038839684632373867895783417738269259432566264029501479718909 : Int) * (31828057300939424344319625158153458574084294764167163918605032678462368078766903214245221306100804531425251752538044674115055 : Int) = (290353765270164705145360659227040268207131668983042453536236462485346659880466085234226896588233821645171799190126846464581 : Int) * 3568531119203927975258601 * 8919091984278299907077406521961766941659872968126605817775285484623996272836798937358185143283692055 := rfl
  have hBridge23 : ((q11EdgeS002G025082E0LogY ^ 2) * q11EdgeS002G025082E0LogH1) = N3.frac (290353765270164705145360659227040268207131668983042453536236462485346659880466085234226896588233821645171799190126846464581) (31828057300939424344319625158153458574084294764167163918605032678462368078766903214245221306100804531425251752538044674115055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (31828057300939424344319625158153458574084294764167163918605032678462368078766903214245221306100804531425251752538044674115055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (31828057300939424344319625158153458574084294764167163918605032678462368078766903214245221306100804531425251752538044674115055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 31828057300939424344319625158153458574084294764167163918605032678462368078766903214245221306100804531425251752538044674115055 + (290353765270164705145360659227040268207131668983042453536236462485346659880466085234226896588233821645171799190126846464581 : Int) * 1) * (31828057300939424344319625158153458574084294764167163918605032678462368078766903214245221306100804531425251752538044674115055 : Int) = (32118411066209589049464985817380498842291426433150206372141269140947714738647369299479448202689038353070423551728171520579636 : Int) * 1 * 31828057300939424344319625158153458574084294764167163918605032678462368078766903214245221306100804531425251752538044674115055 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G025082E0LogY ^ 2) * q11EdgeS002G025082E0LogH1)) = N3.frac (32118411066209589049464985817380498842291426433150206372141269140947714738647369299479448202689038353070423551728171520579636) (31828057300939424344319625158153458574084294764167163918605032678462368078766903214245221306100804531425251752538044674115055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (31828057300939424344319625158153458574084294764167163918605032678462368078766903214245221306100804531425251752538044674115055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (31828057300939424344319625158153458574084294764167163918605032678462368078766903214245221306100804531425251752538044674115055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (32118411066209589049464985817380498842291426433150206372141269140947714738647369299479448202689038353070423551728171520579636 : Int) * 31828057300939424344319625158153458574084294764167163918605032678462368078766903214245221306100804531425251752538044674115055 = (32118411066209589049464985817380498842291426433150206372141269140947714738647369299479448202689038353070423551728171520579636 : Int) * 31828057300939424344319625158153458574084294764167163918605032678462368078766903214245221306100804531425251752538044674115055 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G025082E0LogY ^ 2) * q11EdgeS002G025082E0LogH1)) = q11EdgeS002G025082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G025082E0LogY ^ 2) 0 5 q11EdgeS002G025082E0LogH1 q11EdgeS002G025082E0LogH0 q11EdgeS002G025082E0LogH1_exact hBridge32
theorem q11EdgeS002G025082E0LogP0_exact : (q11EdgeS002G025082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G025082E0LogP0 := by
  have hBridge1 : q11EdgeS002G025082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G025082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G025082E0LogP1_exact : (q11EdgeS002G025082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G025082E0LogP1 := by
  have hBridge1 : q11EdgeS002G025082E0LogP1 = N3.frac (96079937756039113861609) (3568531119203927975258601) := rfl
  have hBridge2 : q11EdgeS002G025082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G025082E0LogY = N3.frac (-309967639853) (1889055615699) := rfl
  have hInt4 : (1889055615699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1889055615699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3568531119203927975258601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-309967639853 : Int) * (-309967639853 : Int) * (3568531119203927975258601 : Int) = (96079937756039113861609 : Int) * 1889055615699 * 1889055615699 := rfl
  have hBridge8 : (q11EdgeS002G025082E0LogY * q11EdgeS002G025082E0LogY) = N3.frac (96079937756039113861609) (3568531119203927975258601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082E0LogY ^ 2) = (q11EdgeS002G025082E0LogY * q11EdgeS002G025082E0LogY) := pow_two q11EdgeS002G025082E0LogY
  have hBridge10 : (q11EdgeS002G025082E0LogY ^ 2) = N3.frac (96079937756039113861609) (3568531119203927975258601) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3568531119203927975258601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3568531119203927975258601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (96079937756039113861609 : Int) * (3568531119203927975258601 : Int) = (96079937756039113861609 : Int) * 1 * 3568531119203927975258601 := rfl
  have hBridge15 : (q11EdgeS002G025082E0LogP0 * (q11EdgeS002G025082E0LogY ^ 2)) = N3.frac (96079937756039113861609) (3568531119203927975258601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3568531119203927975258601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3568531119203927975258601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (96079937756039113861609 : Int) * 3568531119203927975258601 = (96079937756039113861609 : Int) * 3568531119203927975258601 := rfl
  have hBridge19 : (q11EdgeS002G025082E0LogP0 * (q11EdgeS002G025082E0LogY ^ 2)) = q11EdgeS002G025082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082E0LogY ^ 2) 0 q11EdgeS002G025082E0LogP0 q11EdgeS002G025082E0LogP1 q11EdgeS002G025082E0LogP0_exact hBridge19
theorem q11EdgeS002G025082E0LogP2_exact : (q11EdgeS002G025082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G025082E0LogP2 := by
  have hBridge1 : q11EdgeS002G025082E0LogP2 = N3.frac (9231354439204350430313580565912977968004068881) (12734414348726838812531546100902110581592824477201) := rfl
  have hBridge2 : q11EdgeS002G025082E0LogP1 = N3.frac (96079937756039113861609) (3568531119203927975258601) := rfl
  have hBridge3 : q11EdgeS002G025082E0LogY = N3.frac (-309967639853) (1889055615699) := rfl
  have hInt4 : (1889055615699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1889055615699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3568531119203927975258601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-309967639853 : Int) * (-309967639853 : Int) * (3568531119203927975258601 : Int) = (96079937756039113861609 : Int) * 1889055615699 * 1889055615699 := rfl
  have hBridge8 : (q11EdgeS002G025082E0LogY * q11EdgeS002G025082E0LogY) = N3.frac (96079937756039113861609) (3568531119203927975258601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082E0LogY ^ 2) = (q11EdgeS002G025082E0LogY * q11EdgeS002G025082E0LogY) := pow_two q11EdgeS002G025082E0LogY
  have hBridge10 : (q11EdgeS002G025082E0LogY ^ 2) = N3.frac (96079937756039113861609) (3568531119203927975258601) := hBridge9.trans hBridge8
  have hInt11 : (3568531119203927975258601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3568531119203927975258601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12734414348726838812531546100902110581592824477201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (96079937756039113861609 : Int) * (96079937756039113861609 : Int) * (12734414348726838812531546100902110581592824477201 : Int) = (9231354439204350430313580565912977968004068881 : Int) * 3568531119203927975258601 * 3568531119203927975258601 := rfl
  have hBridge15 : (q11EdgeS002G025082E0LogP1 * (q11EdgeS002G025082E0LogY ^ 2)) = N3.frac (9231354439204350430313580565912977968004068881) (12734414348726838812531546100902110581592824477201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12734414348726838812531546100902110581592824477201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12734414348726838812531546100902110581592824477201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9231354439204350430313580565912977968004068881 : Int) * 12734414348726838812531546100902110581592824477201 = (9231354439204350430313580565912977968004068881 : Int) * 12734414348726838812531546100902110581592824477201 := rfl
  have hBridge19 : (q11EdgeS002G025082E0LogP1 * (q11EdgeS002G025082E0LogY ^ 2)) = q11EdgeS002G025082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082E0LogY ^ 2) 1 q11EdgeS002G025082E0LogP1 q11EdgeS002G025082E0LogP2 q11EdgeS002G025082E0LogP1_exact hBridge19
theorem q11EdgeS002G025082E0LogP3_exact : (q11EdgeS002G025082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G025082E0LogP3 := by
  have hBridge1 : q11EdgeS002G025082E0LogP3 = N3.frac (886947959922689349428939303101212203467158689764194148216160337489529) (45443153888268745667255769782438367646928766171366358186595519600603655801) := rfl
  have hBridge2 : q11EdgeS002G025082E0LogP2 = N3.frac (9231354439204350430313580565912977968004068881) (12734414348726838812531546100902110581592824477201) := rfl
  have hBridge3 : q11EdgeS002G025082E0LogY = N3.frac (-309967639853) (1889055615699) := rfl
  have hInt4 : (1889055615699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1889055615699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3568531119203927975258601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-309967639853 : Int) * (-309967639853 : Int) * (3568531119203927975258601 : Int) = (96079937756039113861609 : Int) * 1889055615699 * 1889055615699 := rfl
  have hBridge8 : (q11EdgeS002G025082E0LogY * q11EdgeS002G025082E0LogY) = N3.frac (96079937756039113861609) (3568531119203927975258601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082E0LogY ^ 2) = (q11EdgeS002G025082E0LogY * q11EdgeS002G025082E0LogY) := pow_two q11EdgeS002G025082E0LogY
  have hBridge10 : (q11EdgeS002G025082E0LogY ^ 2) = N3.frac (96079937756039113861609) (3568531119203927975258601) := hBridge9.trans hBridge8
  have hInt11 : (12734414348726838812531546100902110581592824477201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3568531119203927975258601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (45443153888268745667255769782438367646928766171366358186595519600603655801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9231354439204350430313580565912977968004068881 : Int) * (96079937756039113861609 : Int) * (45443153888268745667255769782438367646928766171366358186595519600603655801 : Int) = (886947959922689349428939303101212203467158689764194148216160337489529 : Int) * 12734414348726838812531546100902110581592824477201 * 3568531119203927975258601 := rfl
  have hBridge15 : (q11EdgeS002G025082E0LogP2 * (q11EdgeS002G025082E0LogY ^ 2)) = N3.frac (886947959922689349428939303101212203467158689764194148216160337489529) (45443153888268745667255769782438367646928766171366358186595519600603655801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (45443153888268745667255769782438367646928766171366358186595519600603655801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (45443153888268745667255769782438367646928766171366358186595519600603655801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (886947959922689349428939303101212203467158689764194148216160337489529 : Int) * 45443153888268745667255769782438367646928766171366358186595519600603655801 = (886947959922689349428939303101212203467158689764194148216160337489529 : Int) * 45443153888268745667255769782438367646928766171366358186595519600603655801 := rfl
  have hBridge19 : (q11EdgeS002G025082E0LogP2 * (q11EdgeS002G025082E0LogY ^ 2)) = q11EdgeS002G025082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082E0LogY ^ 2) 2 q11EdgeS002G025082E0LogP2 q11EdgeS002G025082E0LogP3 q11EdgeS002G025082E0LogP2_exact hBridge19
theorem q11EdgeS002G025082E0LogP4_exact : (q11EdgeS002G025082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G025082E0LogP4 := by
  have hBridge1 : q11EdgeS002G025082E0LogP4 = N3.frac (85217904782217867225015423336619148052353376021364844473076002114066634151414844171792592161) (162165308805059998310498300399304853484724963056847378505005190629527204960669071588330638968794401) := rfl
  have hBridge2 : q11EdgeS002G025082E0LogP3 = N3.frac (886947959922689349428939303101212203467158689764194148216160337489529) (45443153888268745667255769782438367646928766171366358186595519600603655801) := rfl
  have hBridge3 : q11EdgeS002G025082E0LogY = N3.frac (-309967639853) (1889055615699) := rfl
  have hInt4 : (1889055615699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1889055615699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3568531119203927975258601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-309967639853 : Int) * (-309967639853 : Int) * (3568531119203927975258601 : Int) = (96079937756039113861609 : Int) * 1889055615699 * 1889055615699 := rfl
  have hBridge8 : (q11EdgeS002G025082E0LogY * q11EdgeS002G025082E0LogY) = N3.frac (96079937756039113861609) (3568531119203927975258601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082E0LogY ^ 2) = (q11EdgeS002G025082E0LogY * q11EdgeS002G025082E0LogY) := pow_two q11EdgeS002G025082E0LogY
  have hBridge10 : (q11EdgeS002G025082E0LogY ^ 2) = N3.frac (96079937756039113861609) (3568531119203927975258601) := hBridge9.trans hBridge8
  have hInt11 : (45443153888268745667255769782438367646928766171366358186595519600603655801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3568531119203927975258601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (162165308805059998310498300399304853484724963056847378505005190629527204960669071588330638968794401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (886947959922689349428939303101212203467158689764194148216160337489529 : Int) * (96079937756039113861609 : Int) * (162165308805059998310498300399304853484724963056847378505005190629527204960669071588330638968794401 : Int) = (85217904782217867225015423336619148052353376021364844473076002114066634151414844171792592161 : Int) * 45443153888268745667255769782438367646928766171366358186595519600603655801 * 3568531119203927975258601 := rfl
  have hBridge15 : (q11EdgeS002G025082E0LogP3 * (q11EdgeS002G025082E0LogY ^ 2)) = N3.frac (85217904782217867225015423336619148052353376021364844473076002114066634151414844171792592161) (162165308805059998310498300399304853484724963056847378505005190629527204960669071588330638968794401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (162165308805059998310498300399304853484724963056847378505005190629527204960669071588330638968794401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (162165308805059998310498300399304853484724963056847378505005190629527204960669071588330638968794401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (85217904782217867225015423336619148052353376021364844473076002114066634151414844171792592161 : Int) * 162165308805059998310498300399304853484724963056847378505005190629527204960669071588330638968794401 = (85217904782217867225015423336619148052353376021364844473076002114066634151414844171792592161 : Int) * 162165308805059998310498300399304853484724963056847378505005190629527204960669071588330638968794401 := rfl
  have hBridge19 : (q11EdgeS002G025082E0LogP3 * (q11EdgeS002G025082E0LogY ^ 2)) = q11EdgeS002G025082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082E0LogY ^ 2) 3 q11EdgeS002G025082E0LogP3 q11EdgeS002G025082E0LogP4 q11EdgeS002G025082E0LogP3_exact hBridge19
theorem q11EdgeS002G025082E0LogP5_exact : (q11EdgeS002G025082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G025082E0LogP5 := by
  have hBridge1 : q11EdgeS002G025082E0LogP5 = N3.frac (8187730987175560619944814929265083970479140067828056414976226504530864324577590701120674499137257326387236732247049) (578691950926171351714902275602790155892441722984857525792818775972043055977580058440822205565469173298640940955237175893001) := rfl
  have hBridge2 : q11EdgeS002G025082E0LogP4 = N3.frac (85217904782217867225015423336619148052353376021364844473076002114066634151414844171792592161) (162165308805059998310498300399304853484724963056847378505005190629527204960669071588330638968794401) := rfl
  have hBridge3 : q11EdgeS002G025082E0LogY = N3.frac (-309967639853) (1889055615699) := rfl
  have hInt4 : (1889055615699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1889055615699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3568531119203927975258601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-309967639853 : Int) * (-309967639853 : Int) * (3568531119203927975258601 : Int) = (96079937756039113861609 : Int) * 1889055615699 * 1889055615699 := rfl
  have hBridge8 : (q11EdgeS002G025082E0LogY * q11EdgeS002G025082E0LogY) = N3.frac (96079937756039113861609) (3568531119203927975258601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082E0LogY ^ 2) = (q11EdgeS002G025082E0LogY * q11EdgeS002G025082E0LogY) := pow_two q11EdgeS002G025082E0LogY
  have hBridge10 : (q11EdgeS002G025082E0LogY ^ 2) = N3.frac (96079937756039113861609) (3568531119203927975258601) := hBridge9.trans hBridge8
  have hInt11 : (162165308805059998310498300399304853484724963056847378505005190629527204960669071588330638968794401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3568531119203927975258601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (578691950926171351714902275602790155892441722984857525792818775972043055977580058440822205565469173298640940955237175893001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (85217904782217867225015423336619148052353376021364844473076002114066634151414844171792592161 : Int) * (96079937756039113861609 : Int) * (578691950926171351714902275602790155892441722984857525792818775972043055977580058440822205565469173298640940955237175893001 : Int) = (8187730987175560619944814929265083970479140067828056414976226504530864324577590701120674499137257326387236732247049 : Int) * 162165308805059998310498300399304853484724963056847378505005190629527204960669071588330638968794401 * 3568531119203927975258601 := rfl
  have hBridge15 : (q11EdgeS002G025082E0LogP4 * (q11EdgeS002G025082E0LogY ^ 2)) = N3.frac (8187730987175560619944814929265083970479140067828056414976226504530864324577590701120674499137257326387236732247049) (578691950926171351714902275602790155892441722984857525792818775972043055977580058440822205565469173298640940955237175893001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (578691950926171351714902275602790155892441722984857525792818775972043055977580058440822205565469173298640940955237175893001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (578691950926171351714902275602790155892441722984857525792818775972043055977580058440822205565469173298640940955237175893001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8187730987175560619944814929265083970479140067828056414976226504530864324577590701120674499137257326387236732247049 : Int) * 578691950926171351714902275602790155892441722984857525792818775972043055977580058440822205565469173298640940955237175893001 = (8187730987175560619944814929265083970479140067828056414976226504530864324577590701120674499137257326387236732247049 : Int) * 578691950926171351714902275602790155892441722984857525792818775972043055977580058440822205565469173298640940955237175893001 := rfl
  have hBridge19 : (q11EdgeS002G025082E0LogP4 * (q11EdgeS002G025082E0LogY ^ 2)) = q11EdgeS002G025082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082E0LogY ^ 2) 4 q11EdgeS002G025082E0LogP4 q11EdgeS002G025082E0LogP5 q11EdgeS002G025082E0LogP4_exact hBridge19
theorem q11EdgeS002G025082E0LogP6_exact : (q11EdgeS002G025082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G025082E0LogP6 := by
  have hBridge1 : q11EdgeS002G025082E0LogP6 = N3.frac (786676683611020552385426696390604322444109510831822363787406702246905721084819153594779488461910438963408671660093437656171076462184641841) (2065080235312874817971746601992162790640433849579678742050773221687772062817359530163378513543668447160258999823357259225148611694662799526080951601) := rfl
  have hBridge2 : q11EdgeS002G025082E0LogP5 = N3.frac (8187730987175560619944814929265083970479140067828056414976226504530864324577590701120674499137257326387236732247049) (578691950926171351714902275602790155892441722984857525792818775972043055977580058440822205565469173298640940955237175893001) := rfl
  have hBridge3 : q11EdgeS002G025082E0LogY = N3.frac (-309967639853) (1889055615699) := rfl
  have hInt4 : (1889055615699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1889055615699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3568531119203927975258601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-309967639853 : Int) * (-309967639853 : Int) * (3568531119203927975258601 : Int) = (96079937756039113861609 : Int) * 1889055615699 * 1889055615699 := rfl
  have hBridge8 : (q11EdgeS002G025082E0LogY * q11EdgeS002G025082E0LogY) = N3.frac (96079937756039113861609) (3568531119203927975258601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082E0LogY ^ 2) = (q11EdgeS002G025082E0LogY * q11EdgeS002G025082E0LogY) := pow_two q11EdgeS002G025082E0LogY
  have hBridge10 : (q11EdgeS002G025082E0LogY ^ 2) = N3.frac (96079937756039113861609) (3568531119203927975258601) := hBridge9.trans hBridge8
  have hInt11 : (578691950926171351714902275602790155892441722984857525792818775972043055977580058440822205565469173298640940955237175893001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3568531119203927975258601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2065080235312874817971746601992162790640433849579678742050773221687772062817359530163378513543668447160258999823357259225148611694662799526080951601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8187730987175560619944814929265083970479140067828056414976226504530864324577590701120674499137257326387236732247049 : Int) * (96079937756039113861609 : Int) * (2065080235312874817971746601992162790640433849579678742050773221687772062817359530163378513543668447160258999823357259225148611694662799526080951601 : Int) = (786676683611020552385426696390604322444109510831822363787406702246905721084819153594779488461910438963408671660093437656171076462184641841 : Int) * 578691950926171351714902275602790155892441722984857525792818775972043055977580058440822205565469173298640940955237175893001 * 3568531119203927975258601 := rfl
  have hBridge15 : (q11EdgeS002G025082E0LogP5 * (q11EdgeS002G025082E0LogY ^ 2)) = N3.frac (786676683611020552385426696390604322444109510831822363787406702246905721084819153594779488461910438963408671660093437656171076462184641841) (2065080235312874817971746601992162790640433849579678742050773221687772062817359530163378513543668447160258999823357259225148611694662799526080951601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2065080235312874817971746601992162790640433849579678742050773221687772062817359530163378513543668447160258999823357259225148611694662799526080951601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2065080235312874817971746601992162790640433849579678742050773221687772062817359530163378513543668447160258999823357259225148611694662799526080951601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (786676683611020552385426696390604322444109510831822363787406702246905721084819153594779488461910438963408671660093437656171076462184641841 : Int) * 2065080235312874817971746601992162790640433849579678742050773221687772062817359530163378513543668447160258999823357259225148611694662799526080951601 = (786676683611020552385426696390604322444109510831822363787406702246905721084819153594779488461910438963408671660093437656171076462184641841 : Int) * 2065080235312874817971746601992162790640433849579678742050773221687772062817359530163378513543668447160258999823357259225148611694662799526080951601 := rfl
  have hBridge19 : (q11EdgeS002G025082E0LogP5 * (q11EdgeS002G025082E0LogY ^ 2)) = q11EdgeS002G025082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082E0LogY ^ 2) 5 q11EdgeS002G025082E0LogP5 q11EdgeS002G025082E0LogP6 q11EdgeS002G025082E0LogP5_exact hBridge19
def q11EdgeS002G025082E0LogPositive : QI := ⟨((1922249465581 : Rat) / 1099511627776), ((961124732933 : Rat) / 549755813888)⟩
theorem q11EdgeS002G025082E0LogPositive_exact : logPos q11EdgeS002G025082E0LogArgument q11EdgeS002G025082E0LogK = q11EdgeS002G025082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G025082E0LogArgument q11EdgeS002G025082E0LogK q11EdgeS002G025082E0LogDown q11EdgeS002G025082E0LogUp q11EdgeS002G025082E0LogY q11EdgeS002G025082E0LogH0 q11EdgeS002G025082E0LogP6 q11EdgeS002G025082E0LogPositive
    q11EdgeS002G025082E0LogDown_exact q11EdgeS002G025082E0LogUp_exact q11EdgeS002G025082E0LogY_exact q11EdgeS002G025082E0LogH0_exact q11EdgeS002G025082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G025082E0LogDown = N3.frac (789543987923) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G025082E0LogUp = N3.frac (197385996981) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G025082E0LogY = N3.frac (-309967639853) (1889055615699) := rfl
  have hBridge7 : q11EdgeS002G025082E0LogH0 = N3.frac (32118411066209589049464985817380498842291426433150206372141269140947714738647369299479448202689038353070423551728171520579636) (31828057300939424344319625158153458574084294764167163918605032678462368078766903214245221306100804531425251752538044674115055) := rfl
  have hBridge8 : q11EdgeS002G025082E0LogP6 = N3.frac (786676683611020552385426696390604322444109510831822363787406702246905721084819153594779488461910438963408671660093437656171076462184641841) (2065080235312874817971746601992162790640433849579678742050773221687772062817359530163378513543668447160258999823357259225148611694662799526080951601) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (789543987923 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 789543987922 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G025082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1889055615699 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1889055615698 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-309967639853 : Int) * 1 < (0 : Int) * 1889055615699 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 309967639852 rfl
  have hBridge16 : q11EdgeS002G025082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G025082E0LogY) = N3.frac (309967639853) (1889055615699) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-309967639853) (1889055615699))
  have hInt18 : (1889055615699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (31828057300939424344319625158153458574084294764167163918605032678462368078766903214245221306100804531425251752538044674115055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (60124970381129176385861338876384471936593098050850003839219087527612743827636576080089548641964768249070778143386834767781983030990248445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-309967639853 : Int) * (32118411066209589049464985817380498842291426433150206372141269140947714738647369299479448202689038353070423551728171520579636 : Int) * (60124970381129176385861338876384471936593098050850003839219087527612743827636576080089548641964768249070778143386834767781983030990248445 : Int) = (-9955668074021463636299695326175551293012872313900347549012510605519623937212427787386934500866283986375437304228246985645239989453833508 : Int) * 1889055615699 * 31828057300939424344319625158153458574084294764167163918605032678462368078766903214245221306100804531425251752538044674115055 := rfl
  have hBridge22 : (q11EdgeS002G025082E0LogY * q11EdgeS002G025082E0LogH0) = N3.frac (-9955668074021463636299695326175551293012872313900347549012510605519623937212427787386934500866283986375437304228246985645239989453833508) (60124970381129176385861338876384471936593098050850003839219087527612743827636576080089548641964768249070778143386834767781983030990248445) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (60124970381129176385861338876384471936593098050850003839219087527612743827636576080089548641964768249070778143386834767781983030990248445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (60124970381129176385861338876384471936593098050850003839219087527612743827636576080089548641964768249070778143386834767781983030990248445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-9955668074021463636299695326175551293012872313900347549012510605519623937212427787386934500866283986375437304228246985645239989453833508 : Int) * (60124970381129176385861338876384471936593098050850003839219087527612743827636576080089548641964768249070778143386834767781983030990248445 : Int) = (-19911336148042927272599390652351102586025744627800695098025021211039247874424855574773869001732567972750874608456493971290479978907667016 : Int) * 1 * 60124970381129176385861338876384471936593098050850003839219087527612743827636576080089548641964768249070778143386834767781983030990248445 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G025082E0LogY * q11EdgeS002G025082E0LogH0)) = N3.frac (-19911336148042927272599390652351102586025744627800695098025021211039247874424855574773869001732567972750874608456493971290479978907667016) (60124970381129176385861338876384471936593098050850003839219087527612743827636576080089548641964768249070778143386834767781983030990248445) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1889055615699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2065080235312874817971746601992162790640433849579678742050773221687772062817359530163378513543668447160258999823357259225148611694662799526080951601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3901051415386798541165330327612716180445902800242220778423345210214416074065018411838226359964222008773442313035618079566804258329636306550931857435142874784099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (309967639853 : Int) * (786676683611020552385426696390604322444109510831822363787406702246905721084819153594779488461910438963408671660093437656171076462184641841 : Int) * (3901051415386798541165330327612716180445902800242220778423345210214416074065018411838226359964222008773442313035618079566804258329636306550931857435142874784099 : Int) = (243844314946293246123587062272534415632380821574810316910126029738907278436864491867102898780513023852950997782392970315736744671785774435758882889373 : Int) * 1889055615699 * 2065080235312874817971746601992162790640433849579678742050773221687772062817359530163378513543668447160258999823357259225148611694662799526080951601 := rfl
  have hBridge32 : ((-q11EdgeS002G025082E0LogY) * q11EdgeS002G025082E0LogP6) = N3.frac (243844314946293246123587062272534415632380821574810316910126029738907278436864491867102898780513023852950997782392970315736744671785774435758882889373) (3901051415386798541165330327612716180445902800242220778423345210214416074065018411838226359964222008773442313035618079566804258329636306550931857435142874784099) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1889055615699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1889055615699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3568531119203927975258601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-309967639853 : Int) * (-309967639853 : Int) * (3568531119203927975258601 : Int) = (96079937756039113861609 : Int) * 1889055615699 * 1889055615699 := rfl
  have hBridge37 : (q11EdgeS002G025082E0LogY * q11EdgeS002G025082E0LogY) = N3.frac (96079937756039113861609) (3568531119203927975258601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G025082E0LogY ^ 2) = (q11EdgeS002G025082E0LogY * q11EdgeS002G025082E0LogY) := pow_two q11EdgeS002G025082E0LogY
  have hBridge39 : (q11EdgeS002G025082E0LogY ^ 2) = N3.frac (96079937756039113861609) (3568531119203927975258601) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3568531119203927975258601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3568531119203927975258601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3568531119203927975258601 - (96079937756039113861609 : Int) * 1) * (3568531119203927975258601 : Int) = (3472451181447888861396992 : Int) * 1 * 3568531119203927975258601 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G025082E0LogY ^ 2)) = N3.frac (3472451181447888861396992) (3568531119203927975258601) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3901051415386798541165330327612716180445902800242220778423345210214416074065018411838226359964222008773442313035618079566804258329636306550931857435142874784099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3568531119203927975258601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3796018626081296966912242415098531602751614291274612092270170001559959116023056925925641246320359236314867866623068257036304330722191745391391247828671851921408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3472451181447888861396992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (243844314946293246123587062272534415632380821574810316910126029738907278436864491867102898780513023852950997782392970315736744671785774435758882889373 : Int) * 3568531119203927975258601 * (3796018626081296966912242415098531602751614291274612092270170001559959116023056925925641246320359236314867866623068257036304330722191745391391247828671851921408 : Int) = (243844314946293246123587062272534415632380821574810316910126029738907278436864491867102898780513023852950997782392970315736744671785774435758882889373 : Int) * 3901051415386798541165330327612716180445902800242220778423345210214416074065018411838226359964222008773442313035618079566804258329636306550931857435142874784099 * (3472451181447888861396992 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G025082E0LogY) * q11EdgeS002G025082E0LogP6) / ((1 : Rat) - (q11EdgeS002G025082E0LogY ^ 2))) = N3.frac (243844314946293246123587062272534415632380821574810316910126029738907278436864491867102898780513023852950997782392970315736744671785774435758882889373) (3796018626081296966912242415098531602751614291274612092270170001559959116023056925925641246320359236314867866623068257036304330722191745391391247828671851921408) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3796018626081296966912242415098531602751614291274612092270170001559959116023056925925641246320359236314867866623068257036304330722191745391391247828671851921408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1898009313040648483456121207549265801375807145637306046135085000779979558011528462962820623160179618157433933311534128518152165361095872695695623914335925960704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (243844314946293246123587062272534415632380821574810316910126029738907278436864491867102898780513023852950997782392970315736744671785774435758882889373 : Int) * (1898009313040648483456121207549265801375807145637306046135085000779979558011528462962820623160179618157433933311534128518152165361095872695695623914335925960704 : Int) = (243844314946293246123587062272534415632380821574810316910126029738907278436864491867102898780513023852950997782392970315736744671785774435758882889373 : Int) * 1 * 3796018626081296966912242415098531602751614291274612092270170001559959116023056925925641246320359236314867866623068257036304330722191745391391247828671851921408 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G025082E0LogY) * q11EdgeS002G025082E0LogP6) / ((1 : Rat) - (q11EdgeS002G025082E0LogY ^ 2)))) = N3.frac (243844314946293246123587062272534415632380821574810316910126029738907278436864491867102898780513023852950997782392970315736744671785774435758882889373) (1898009313040648483456121207549265801375807145637306046135085000779979558011528462962820623160179618157433933311534128518152165361095872695695623914335925960704) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS002G025082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS002G025082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G025082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G025082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((197385996981 : Int) * 1099511627776 - (789543987923 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G025082E0LogUp - q11EdgeS002G025082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (789543987923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (789543987923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (789543987923 : Int) = (1 : Int) * 1099511627776 * (789543987923 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G025082E0LogUp - q11EdgeS002G025082E0LogDown) / q11EdgeS002G025082E0LogDown) = N3.frac (1) (789543987923) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (60124970381129176385861338876384471936593098050850003839219087527612743827636576080089548641964768249070778143386834767781983030990248445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1898009313040648483456121207549265801375807145637306046135085000779979558011528462962820623160179618157433933311534128518152165361095872695695623914335925960704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (104390512217235666590086666415209619075669393010051832537429675042898875690634065462955134273809878998658866332134377068498369094860272998263259315288475927838720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-19911336148042927272599390652351102586025744627800695098025021211039247874424855574773869001732567972750874608456493971290479978907667016 : Int) * 1898009313040648483456121207549265801375807145637306046135085000779979558011528462962820623160179618157433933311534128518152165361095872695695623914335925960704 - (243844314946293246123587062272534415632380821574810316910126029738907278436864491867102898780513023852950997782392970315736744671785774435758882889373 : Int) * 60124970381129176385861338876384471936593098050850003839219087527612743827636576080089548641964768249070778143386834767781983030990248445) * (104390512217235666590086666415209619075669393010051832537429675042898875690634065462955134273809878998658866332134377068498369094860272998263259315288475927838720 : Int) = (-34570571379150296983383417659772879411927698175990106847420542602839856719123244320909381007012753176543908837699279361781974648480422783053595157841749218923451 : Int) * 60124970381129176385861338876384471936593098050850003839219087527612743827636576080089548641964768249070778143386834767781983030990248445 * 1898009313040648483456121207549265801375807145637306046135085000779979558011528462962820623160179618157433933311534128518152165361095872695695623914335925960704 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G025082E0LogY * q11EdgeS002G025082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G025082E0LogY) * q11EdgeS002G025082E0LogP6) / ((1 : Rat) - (q11EdgeS002G025082E0LogY ^ 2))))) = N3.frac (-34570571379150296983383417659772879411927698175990106847420542602839856719123244320909381007012753176543908837699279361781974648480422783053595157841749218923451) (104390512217235666590086666415209619075669393010051832537429675042898875690634065462955134273809878998658866332134377068498369094860272998263259315288475927838720) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G025082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (104390512217235666590086666415209619075669393010051832537429675042898875690634065462955134273809878998658866332134377068498369094860272998263259315288475927838720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (9955455037807051333435694352646791369978846837048705343001334671296966141761213823600305011158931636682402260983884531831585797773387241197896892098281472000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-34570571379150296983383417659772879411927698175990106847420542602839856719123244320909381007012753176543908837699279361781974648480422783053595157841749218923451 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 104390512217235666590086666415209619075669393010051832537429675042898875690634065462955134273809878998658866332134377068498369094860272998263259315288475927838720) * (9955455037807051333435694352646791369978846837048705343001334671296966141761213823600305011158931636682402260983884531831585797773387241197896892098281472000000000000000000000 : Int) = (17404880169163321026293790896579730367062328147928097028757522544307911900386690276483477632708585864262838839402626827774929279570849937860449932417096884868694822741777868597 : Int) * 104390512217235666590086666415209619075669393010051832537429675042898875690634065462955134273809878998658866332134377068498369094860272998263259315288475927838720 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G025082E0LogY * q11EdgeS002G025082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G025082E0LogY) * q11EdgeS002G025082E0LogP6) / ((1 : Rat) - (q11EdgeS002G025082E0LogY ^ 2))))) + ((q11EdgeS002G025082E0LogK : Rat) * L2.lo)) = N3.frac (17404880169163321026293790896579730367062328147928097028757522544307911900386690276483477632708585864262838839402626827774929279570849937860449932417096884868694822741777868597) (9955455037807051333435694352646791369978846837048705343001334671296966141761213823600305011158931636682402260983884531831585797773387241197896892098281472000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (60124970381129176385861338876384471936593098050850003839219087527612743827636576080089548641964768249070778143386834767781983030990248445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1898009313040648483456121207549265801375807145637306046135085000779979558011528462962820623160179618157433933311534128518152165361095872695695623914335925960704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (34796837405745222196695555471736539691889797670017277512476558347632958563544688487651711424603292999552955444044792356166123031620090999421086438429491975946240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-19911336148042927272599390652351102586025744627800695098025021211039247874424855574773869001732567972750874608456493971290479978907667016 : Int) * 1898009313040648483456121207549265801375807145637306046135085000779979558011528462962820623160179618157433933311534128518152165361095872695695623914335925960704 + (243844314946293246123587062272534415632380821574810316910126029738907278436864491867102898780513023852950997782392970315736744671785774435758882889373 : Int) * 60124970381129176385861338876384471936593098050850003839219087527612743827636576080089548641964768249070778143386834767781983030990248445) * (34796837405745222196695555471736539691889797670017277512476558347632958563544688487651711424603292999552955444044792356166123031620090999421086438429491975946240 : Int) = (-11523523784109140779763720195392767520649637485476072158063802580908664482614481230951428967210478103562492071291556535239582637916460289719053323302757367030807 : Int) * 60124970381129176385861338876384471936593098050850003839219087527612743827636576080089548641964768249070778143386834767781983030990248445 * 1898009313040648483456121207549265801375807145637306046135085000779979558011528462962820623160179618157433933311534128518152165361095872695695623914335925960704 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G025082E0LogY * q11EdgeS002G025082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G025082E0LogY) * q11EdgeS002G025082E0LogP6) / ((1 : Rat) - (q11EdgeS002G025082E0LogY ^ 2))))) = N3.frac (-11523523784109140779763720195392767520649637485476072158063802580908664482614481230951428967210478103562492071291556535239582637916460289719053323302757367030807) (34796837405745222196695555471736539691889797670017277512476558347632958563544688487651711424603292999552955444044792356166123031620090999421086438429491975946240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (34796837405745222196695555471736539691889797670017277512476558347632958563544688487651711424603292999552955444044792356166123031620090999421086438429491975946240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (789543987923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (34796837405745222196695555471736539691889797670017277512476558347632958563544688487651711424603292999552955444044792356166123031620090999421086438429491975946240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-11523523784109140779763720195392767520649637485476072158063802580908664482614481230951428967210478103562492071291556535239582637916460289719053323302757367030807 : Int) * 789543987923 + (1 : Int) * 34796837405745222196695555471736539691889797670017277512476558347632958563544688487651711424603292999552955444044792356166123031620090999421086438429491975946240) * (34796837405745222196695555471736539691889797670017277512476558347632958563544688487651711424603292999552955444044792356166123031620090999421086438429491975946240 : Int) = (-11523523784065068710394560776832137773063103991086329712532031340547547397070364626075904708183295086915044196251304260122335823366345410303393791088794298491927 : Int) * 34796837405745222196695555471736539691889797670017277512476558347632958563544688487651711424603292999552955444044792356166123031620090999421086438429491975946240 * 789543987923 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G025082E0LogY * q11EdgeS002G025082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G025082E0LogY) * q11EdgeS002G025082E0LogP6) / ((1 : Rat) - (q11EdgeS002G025082E0LogY ^ 2))))) + ((q11EdgeS002G025082E0LogUp - q11EdgeS002G025082E0LogDown) / q11EdgeS002G025082E0LogDown)) = N3.frac (-11523523784065068710394560776832137773063103991086329712532031340547547397070364626075904708183295086915044196251304260122335823366345410303393791088794298491927) (34796837405745222196695555471736539691889797670017277512476558347632958563544688487651711424603292999552955444044792356166123031620090999421086438429491975946240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G025082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (34796837405745222196695555471736539691889797670017277512476558347632958563544688487651711424603292999552955444044792356166123031620090999421086438429491975946240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (3318485012602350444478564784215597123326282279016235114333778223765655380587071274533435003719643878894134086994628177277195265924462413732632297366093824000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-11523523784065068710394560776832137773063103991086329712532031340547547397070364626075904708183295086915044196251304260122335823366345410303393791088794298491927 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 34796837405745222196695555471736539691889797670017277512476558347632958563544688487651711424603292999552955444044792356166123031620090999421086438429491975946240) * (3318485012602350444478564784215597123326282279016235114333778223765655380587071274533435003719643878894134086994628177277195265924462413732632297366093824000000000000000000000 : Int) = (5801626723911319603512550598705547542134479656295625981245547496618572880876006472948384409951691672777822705600143575796133239108105504600795121994077204829000638404168768921 : Int) * 34796837405745222196695555471736539691889797670017277512476558347632958563544688487651711424603292999552955444044792356166123031620090999421086438429491975946240 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G025082E0LogY * q11EdgeS002G025082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G025082E0LogY) * q11EdgeS002G025082E0LogP6) / ((1 : Rat) - (q11EdgeS002G025082E0LogY ^ 2))))) + ((q11EdgeS002G025082E0LogUp - q11EdgeS002G025082E0LogDown) / q11EdgeS002G025082E0LogDown)) + ((q11EdgeS002G025082E0LogK : Rat) * L2.hi)) = N3.frac (5801626723911319603512550598705547542134479656295625981245547496618572880876006472948384409951691672777822705600143575796133239108105504600795121994077204829000638404168768921) (3318485012602350444478564784215597123326282279016235114333778223765655380587071274533435003719643878894134086994628177277195265924462413732632297366093824000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (9955455037807051333435694352646791369978846837048705343001334671296966141761213823600305011158931636682402260983884531831585797773387241197896892098281472000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1922249465581 : Int) * 9955455037807051333435694352646791369978846837048705343001334671296966141761213823600305011158931636682402260983884531831585797773387241197896892098281472000000000000000000000 ≤ (17404880169163321026293790896579730367062328147928097028757522544307911900386690276483477632708585864262838839402626827774929279570849937860449932417096884868694822741777868597 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2706765724136019095195343059637217385159249042997825026689830802626631211944072059851723399036316614798742290421517478585033759950508826609004773763493345395967621299303350272 rfl
  have hInt115 : (17404880169163321026293790896579730367062328147928097028757522544307911900386690276483477632708585864262838839402626827774929279570849937860449932417096884868694822741777868597 : Int) * 1099511627776 < ((1922249465581 : Int)+1) * 9955455037807051333435694352646791369978846837048705343001334671296966141761213823600305011158931636682402260983884531831585797773387241197896892098281472000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7248689313671032238240351293009573984819597794050880316311503868670334929817141763748581612122615021883659970562367053246552037822878414588892118334788126604032378700696649727 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G025082E0LogY * q11EdgeS002G025082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G025082E0LogY) * q11EdgeS002G025082E0LogP6) / ((1 : Rat) - (q11EdgeS002G025082E0LogY ^ 2))))) + ((q11EdgeS002G025082E0LogK : Rat) * L2.lo))) = N3.frac (1922249465581) 1099511627776 := root129_rdn_cert (1922249465581 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (3318485012602350444478564784215597123326282279016235114333778223765655380587071274533435003719643878894134086994628177277195265924462413732632297366093824000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1922249465866 : Int)-1) * 3318485012602350444478564784215597123326282279016235114333778223765655380587071274533435003719643878894134086994628177277195265924462413732632297366093824000000000000000000000 < (5801626723911319603512550598705547542134479656295625981245547496618572880876006472948384409951691672777822705600143575796133239108105504600795121994077204829000638404168768921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 601223187796941128069383257661029433187882716806779998509419780906570297210439631586070248542195020432837107548562889727995564345027115166626967075341903110782100550709149695 rfl
  have hInt119 : (5801626723911319603512550598705547542134479656295625981245547496618572880876006472948384409951691672777822705600143575796133239108105504600795121994077204829000638404168768921 : Int) * 1099511627776 ≤ (1922249465866 : Int) * 3318485012602350444478564784215597123326282279016235114333778223765655380587071274533435003719643878894134086994628177277195265924462413732632297366093824000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2717261824805409316409181526554567690138399562209455115824358442859085083376631642947364755177448858461296979446065287549199701579435298566005330290751920889217899449290850304 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G025082E0LogY * q11EdgeS002G025082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G025082E0LogY) * q11EdgeS002G025082E0LogP6) / ((1 : Rat) - (q11EdgeS002G025082E0LogY ^ 2))))) + ((q11EdgeS002G025082E0LogUp - q11EdgeS002G025082E0LogDown) / q11EdgeS002G025082E0LogDown)) + ((q11EdgeS002G025082E0LogK : Rat) * L2.hi))) = N3.frac (1922249465866) 1099511627776 := root129_rup_cert (1922249465866 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G025082E0LogPositive.lo = N3.frac (1922249465581) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G025082E0LogPositive.hi = N3.frac (961124732933) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1922249465581 : Int) * 1099511627776 = (1922249465581 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G025082E0LogY * q11EdgeS002G025082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G025082E0LogY) * q11EdgeS002G025082E0LogP6) / ((1 : Rat) - (q11EdgeS002G025082E0LogY ^ 2))))) + ((q11EdgeS002G025082E0LogK : Rat) * L2.lo))) = q11EdgeS002G025082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1922249465866 : Int) * 549755813888 = (961124732933 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G025082E0LogY * q11EdgeS002G025082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G025082E0LogY) * q11EdgeS002G025082E0LogP6) / ((1 : Rat) - (q11EdgeS002G025082E0LogY ^ 2))))) + ((q11EdgeS002G025082E0LogUp - q11EdgeS002G025082E0LogDown) / q11EdgeS002G025082E0LogDown)) + ((q11EdgeS002G025082E0LogK : Rat) * L2.hi))) = q11EdgeS002G025082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G025082E0LogValue : QI := ⟨((1922249465581 : Rat) / 1099511627776), ((961124732933 : Rat) / 549755813888)⟩
theorem q11EdgeS002G025082E0LogValue_exact : logI q11EdgeS002G025082E0LogArgument = q11EdgeS002G025082E0LogValue := by
  refine q11LogI082_exact q11EdgeS002G025082E0LogArgument q11EdgeS002G025082E0LogK q11EdgeS002G025082E0LogPositive q11EdgeS002G025082E0LogValue q11EdgeS002G025082E0LogK_exact q11EdgeS002G025082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G025082E0LogArgument = N3.frac (145512373519831733040668254779734235479574001) (25329897560729137168116225845975250025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25329897560729137168116225845975250025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25329897560729137168116225845975250024999999 rfl
  have hInt7 : (0 : Int) * 25329897560729137168116225845975250025000000 < (145512373519831733040668254779734235479574001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 145512373519831733040668254779734235479574000 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G025082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G025082E0LogPositive.lo = N3.frac (1922249465581) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G025082E0LogPositive.hi = N3.frac (961124732933) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G025082E0LogValue.lo = N3.frac (1922249465581) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G025082E0LogValue.hi = N3.frac (961124732933) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1922249465581 : Int) * 1099511627776 = (1922249465581 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G025082E0LogPositive.lo = q11EdgeS002G025082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (961124732933 : Int) * 549755813888 = (961124732933 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G025082E0LogPositive.hi = q11EdgeS002G025082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G025082E0AtanMagnitude : Rat := ((12027061178291555287001 : Rat) / 928532677650000000000)
def q11EdgeS002G025082E0AtanReduced : Rat := ((928532677650000000000 : Rat) / 12027061178291555287001)
def q11EdgeS002G025082E0AtanRatio : Rat := ((928532677650000000000 : Rat) / 12027061178291555287001)
def q11EdgeS002G025082E0AtanDown : Rat := ((84886279425 : Rat) / 1099511627776)
def q11EdgeS002G025082E0AtanUp : Rat := ((42443139713 : Rat) / 549755813888)
def q11EdgeS002G025082E0AtanIndex : Nat := 0
theorem q11EdgeS002G025082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G025082E0AtanArgument = q11EdgeS002G025082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS002G025082E0AtanArgument = N3.frac (12027061178291555287001) (928532677650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (928532677650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 928532677649999999999 rfl
  have hInt5 : (0 : Int) * 928532677650000000000 ≤ (12027061178291555287001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12027061178291555287001 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G025082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G025082E0AtanMagnitude = N3.frac (12027061178291555287001) (928532677650000000000) := rfl
  have hInt8 : (928532677650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (928532677650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12027061178291555287001 : Int) * 928532677650000000000 = (12027061178291555287001 : Int) * 928532677650000000000 := rfl
  have hBridge11 : q11EdgeS002G025082E0AtanArgument = q11EdgeS002G025082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G025082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS002G025082E0AtanMagnitude = q11EdgeS002G025082E0AtanReduced := by
  have hBridge1 : q11EdgeS002G025082E0AtanMagnitude = N3.frac (12027061178291555287001) (928532677650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (928532677650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 928532677649999999999 rfl
  have hInt5 : (1 : Int) * 928532677650000000000 < (12027061178291555287001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11098528500641555287000 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G025082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (928532677650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12027061178291555287001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12027061178291555287001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 928532677650000000000 * (12027061178291555287001 : Int) = (928532677650000000000 : Int) * 1 * (12027061178291555287001 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G025082E0AtanMagnitude) = N3.frac (928532677650000000000) (12027061178291555287001) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G025082E0AtanReduced = N3.frac (928532677650000000000) (12027061178291555287001) := rfl
  have hInt14 : (12027061178291555287001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (12027061178291555287001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (928532677650000000000 : Int) * 12027061178291555287001 = (928532677650000000000 : Int) * 12027061178291555287001 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G025082E0AtanMagnitude) = q11EdgeS002G025082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G025082E0AtanIndex_exact : atIdx q11EdgeS002G025082E0AtanReduced = q11EdgeS002G025082E0AtanIndex := by
  have hBridge1 : q11EdgeS002G025082E0AtanReduced = N3.frac (928532677650000000000) (12027061178291555287001) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (12027061178291555287001 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12027061178291555287000 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (928532677650000000000 : Int) * 8 < (1 : Int) * 12027061178291555287001 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4598799757091555287000 rfl
  have hBridge13 : q11EdgeS002G025082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G025082E0AtanIndex]
theorem q11EdgeS002G025082E0AtanRatio_exact : (q11EdgeS002G025082E0AtanReduced - (q11EdgeS002G025082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS002G025082E0AtanReduced * ((q11EdgeS002G025082E0AtanIndex : Rat) / 4)) = q11EdgeS002G025082E0AtanRatio := by
  have hBridge1 : q11EdgeS002G025082E0AtanReduced = N3.frac (928532677650000000000) (12027061178291555287001) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G025082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G025082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G025082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G025082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (12027061178291555287001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12027061178291555287001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((928532677650000000000 : Int) * 1 - (0 : Int) * 12027061178291555287001) * (12027061178291555287001 : Int) = (928532677650000000000 : Int) * 12027061178291555287001 * 1 := rfl
  have hBridge16 : (q11EdgeS002G025082E0AtanReduced - ((q11EdgeS002G025082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (928532677650000000000) (12027061178291555287001) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (12027061178291555287001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (928532677650000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 12027061178291555287001 * 1 := rfl
  have hBridge22 : (q11EdgeS002G025082E0AtanReduced * ((q11EdgeS002G025082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G025082E0AtanReduced * ((q11EdgeS002G025082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (12027061178291555287001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12027061178291555287001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (928532677650000000000 : Int) * 1 * (12027061178291555287001 : Int) = (928532677650000000000 : Int) * 12027061178291555287001 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G025082E0AtanReduced - ((q11EdgeS002G025082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G025082E0AtanReduced * ((q11EdgeS002G025082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (928532677650000000000) (12027061178291555287001) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G025082E0AtanRatio = N3.frac (928532677650000000000) (12027061178291555287001) := rfl
  have hInt35 : (12027061178291555287001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (12027061178291555287001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (928532677650000000000 : Int) * 12027061178291555287001 = (928532677650000000000 : Int) * 12027061178291555287001 := rfl
  have hBridge38 : ((q11EdgeS002G025082E0AtanReduced - ((q11EdgeS002G025082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G025082E0AtanReduced * ((q11EdgeS002G025082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G025082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G025082E0AtanDown_exact : rdn q11EdgeS002G025082E0AtanRatio = q11EdgeS002G025082E0AtanDown := by
  have hBridge1 : q11EdgeS002G025082E0AtanRatio = N3.frac (928532677650000000000) (12027061178291555287001) := rfl
  have hInt2 : 0 < (12027061178291555287001 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (84886279425 : Int) * 12027061178291555287001 ≤ (928532677650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4132688196197043745575 rfl
  have hInt4 : (928532677650000000000 : Int) * 1099511627776 < ((84886279425 : Int)+1) * 12027061178291555287001 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7894372982094511541425 rfl
  have hBridge5 : (rdn q11EdgeS002G025082E0AtanRatio) = N3.frac (84886279425) 1099511627776 := root129_rdn_cert (84886279425 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G025082E0AtanDown = N3.frac (84886279425) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (84886279425 : Int) * 1099511627776 = (84886279425 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G025082E0AtanRatio) = q11EdgeS002G025082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G025082E0AtanUp_exact : rup q11EdgeS002G025082E0AtanRatio = q11EdgeS002G025082E0AtanUp := by
  have hBridge1 : q11EdgeS002G025082E0AtanRatio = N3.frac (928532677650000000000) (12027061178291555287001) := rfl
  have hInt2 : 0 < (12027061178291555287001 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((84886279426 : Int)-1) * 12027061178291555287001 < (928532677650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4132688196197043745574 rfl
  have hInt4 : (928532677650000000000 : Int) * 1099511627776 ≤ (84886279426 : Int) * 12027061178291555287001 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7894372982094511541426 rfl
  have hBridge5 : (rup q11EdgeS002G025082E0AtanRatio) = N3.frac (84886279426) 1099511627776 := root129_rup_cert (84886279426 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G025082E0AtanUp = N3.frac (42443139713) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (84886279426 : Int) * 549755813888 = (42443139713 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G025082E0AtanRatio) = q11EdgeS002G025082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G025082E0AtanH0 : Rat := ((198439605563383651176979825677737598167144174491030871043505982827866731449061987751441856531712378827202488713872881795577 : Rat) / (77 * 2 ^ 400))
def q11EdgeS002G025082E0AtanH1 : Rat := ((163885306688228362386000910281557302161042466982746206220148674531680277839049177158373043750291477 : Rat) / (231 * 2 ^ 320))
def q11EdgeS002G025082E0AtanH2 : Rat := ((135470684782657415987655831798230541503976428773366259212318173449861350877 : Rat) / (385 * 2 ^ 240))
def q11EdgeS002G025082E0AtanH3 : Rat := ((16002352880048242215632334314854790978942067887111 : Rat) / (77 * 2 ^ 160))
def q11EdgeS002G025082E0AtanH4 : Rat := ((13233332891849348316792311 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G025082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G025082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G025082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G025082E0AtanP1 : Rat := ((7205680434619178330625 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G025082E0AtanP2 : Rat := ((51921830525853630720666072787615561812890625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G025082E0AtanP3 : Rat := ((374132118349756310379757057106058525905774089282108365793212890625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G025082E0AtanP4 : Rat := ((2695876485155465914844443578199043917390110594408142874313944578585332942822418212890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G025082E0AtanP5 : Rat := ((19425624443234660492398271223793270694350917911963534004450271988096906381798375228837826629414463043212890625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G025082E0AtanP6 : Rat := ((139974841980876062494817260851534207982134296656812707468026985491359099941671328483635826762185123078349240221471846103668212890625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G025082E0AtanH6_exact : hsum (-q11EdgeS002G025082E0AtanDown ^ 2) 6 0 = q11EdgeS002G025082E0AtanH6 := by
  have hBridge1 : q11EdgeS002G025082E0AtanDown = N3.frac (84886279425) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (84886279425 : Int) * (84886279425 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7205680434619178330625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G025082E0AtanDown * q11EdgeS002G025082E0AtanDown) = N3.frac (7205680434619178330625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082E0AtanDown ^ 2) = (q11EdgeS002G025082E0AtanDown * q11EdgeS002G025082E0AtanDown) := pow_two q11EdgeS002G025082E0AtanDown
  have hBridge8 : (q11EdgeS002G025082E0AtanDown ^ 2) = N3.frac (7205680434619178330625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G025082E0AtanDown ^ 2)) = N3.frac (-7205680434619178330625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7205680434619178330625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G025082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G025082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G025082E0AtanH5_exact : hsum (-q11EdgeS002G025082E0AtanDown ^ 2) 5 1 = q11EdgeS002G025082E0AtanH5 := by
  have hBridge1 : q11EdgeS002G025082E0AtanDown = N3.frac (84886279425) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (84886279425 : Int) * (84886279425 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7205680434619178330625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G025082E0AtanDown * q11EdgeS002G025082E0AtanDown) = N3.frac (7205680434619178330625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082E0AtanDown ^ 2) = (q11EdgeS002G025082E0AtanDown * q11EdgeS002G025082E0AtanDown) := pow_two q11EdgeS002G025082E0AtanDown
  have hBridge8 : (q11EdgeS002G025082E0AtanDown ^ 2) = N3.frac (7205680434619178330625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G025082E0AtanDown ^ 2)) = N3.frac (-7205680434619178330625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7205680434619178330625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G025082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G025082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-7205680434619178330625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G025082E0AtanDown ^ 2)) * q11EdgeS002G025082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G025082E0AtanDown ^ 2)) * q11EdgeS002G025082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G025082E0AtanDown ^ 2)) * q11EdgeS002G025082E0AtanH6)) = q11EdgeS002G025082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G025082E0AtanDown ^ 2) 5 0 q11EdgeS002G025082E0AtanH6 q11EdgeS002G025082E0AtanH5 q11EdgeS002G025082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d52638cb14cc8bf7 : q11EdgeS002G025082E0AtanH4 = N3.frac (13233332891849348316792311) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G025082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082E0AtanH4_exact : hsum (-q11EdgeS002G025082E0AtanDown ^ 2) 4 2 = q11EdgeS002G025082E0AtanH4 := by
  have hBridge1 : q11EdgeS002G025082E0AtanDown = N3.frac (84886279425) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (84886279425 : Int) * (84886279425 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7205680434619178330625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G025082E0AtanDown * q11EdgeS002G025082E0AtanDown) = N3.frac (7205680434619178330625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082E0AtanDown ^ 2) = (q11EdgeS002G025082E0AtanDown * q11EdgeS002G025082E0AtanDown) := pow_two q11EdgeS002G025082E0AtanDown
  have hBridge8 : (q11EdgeS002G025082E0AtanDown ^ 2) = N3.frac (7205680434619178330625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G025082E0AtanDown ^ 2)) = N3.frac (-7205680434619178330625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7205680434619178330625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G025082E0AtanH4 = N3.frac (13233332891849348316792311) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d52638cb14cc8bf7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G025082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-7205680434619178330625 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-7205680434619178330625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G025082E0AtanDown ^ 2)) * q11EdgeS002G025082E0AtanH5) = N3.frac (-7205680434619178330625) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-7205680434619178330625 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13233332891849348316792311 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G025082E0AtanDown ^ 2)) * q11EdgeS002G025082E0AtanH5)) = N3.frac (13233332891849348316792311) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13233332891849348316792311 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13233332891849348316792311 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G025082E0AtanDown ^ 2)) * q11EdgeS002G025082E0AtanH5)) = q11EdgeS002G025082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G025082E0AtanDown ^ 2) 4 1 q11EdgeS002G025082E0AtanH5 q11EdgeS002G025082E0AtanH4 q11EdgeS002G025082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_3c28cd18d966c627 : q11EdgeS002G025082E0AtanH3 = N3.frac (16002352880048242215632334314854790978942067887111) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G025082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082E0AtanH3_exact : hsum (-q11EdgeS002G025082E0AtanDown ^ 2) 3 3 = q11EdgeS002G025082E0AtanH3 := by
  have hBridge1 : q11EdgeS002G025082E0AtanDown = N3.frac (84886279425) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (84886279425 : Int) * (84886279425 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7205680434619178330625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G025082E0AtanDown * q11EdgeS002G025082E0AtanDown) = N3.frac (7205680434619178330625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082E0AtanDown ^ 2) = (q11EdgeS002G025082E0AtanDown * q11EdgeS002G025082E0AtanDown) := pow_two q11EdgeS002G025082E0AtanDown
  have hBridge8 : (q11EdgeS002G025082E0AtanDown ^ 2) = N3.frac (7205680434619178330625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G025082E0AtanDown ^ 2)) = N3.frac (-7205680434619178330625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7205680434619178330625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G025082E0AtanH3 = N3.frac (16002352880048242215632334314854790978942067887111) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3c28cd18d966c627
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G025082E0AtanH4 = N3.frac (13233332891849348316792311) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d52638cb14cc8bf7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-7205680434619178330625 : Int) * (13233332891849348316792311 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-10595018655955697801171263574903176753312869375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G025082E0AtanDown ^ 2)) * q11EdgeS002G025082E0AtanH4) = N3.frac (-10595018655955697801171263574903176753312869375) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-10595018655955697801171263574903176753312869375 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16002352880048242215632334314854790978942067887111 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G025082E0AtanDown ^ 2)) * q11EdgeS002G025082E0AtanH4)) = N3.frac (16002352880048242215632334314854790978942067887111) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16002352880048242215632334314854790978942067887111 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16002352880048242215632334314854790978942067887111 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G025082E0AtanDown ^ 2)) * q11EdgeS002G025082E0AtanH4)) = q11EdgeS002G025082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G025082E0AtanDown ^ 2) 3 2 q11EdgeS002G025082E0AtanH4 q11EdgeS002G025082E0AtanH3 q11EdgeS002G025082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d36bdee519dde575 : q11EdgeS002G025082E0AtanH2 = N3.frac (135470684782657415987655831798230541503976428773366259212318173449861350877) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G025082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082E0AtanH2_exact : hsum (-q11EdgeS002G025082E0AtanDown ^ 2) 2 4 = q11EdgeS002G025082E0AtanH2 := by
  have hBridge1 : q11EdgeS002G025082E0AtanDown = N3.frac (84886279425) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (84886279425 : Int) * (84886279425 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7205680434619178330625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G025082E0AtanDown * q11EdgeS002G025082E0AtanDown) = N3.frac (7205680434619178330625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082E0AtanDown ^ 2) = (q11EdgeS002G025082E0AtanDown * q11EdgeS002G025082E0AtanDown) := pow_two q11EdgeS002G025082E0AtanDown
  have hBridge8 : (q11EdgeS002G025082E0AtanDown ^ 2) = N3.frac (7205680434619178330625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G025082E0AtanDown ^ 2)) = N3.frac (-7205680434619178330625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7205680434619178330625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G025082E0AtanH2 = N3.frac (135470684782657415987655831798230541503976428773366259212318173449861350877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d36bdee519dde575
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G025082E0AtanH3 = N3.frac (16002352880048242215632334314854790978942067887111) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3c28cd18d966c627
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-7205680434619178330625 : Int) * (16002352880048242215632334314854790978942067887111 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-115307841055635478051615151794836842947966257211280112609100809934074375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G025082E0AtanDown ^ 2)) * q11EdgeS002G025082E0AtanH3) = N3.frac (-115307841055635478051615151794836842947966257211280112609100809934074375) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-115307841055635478051615151794836842947966257211280112609100809934074375 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135470684782657415987655831798230541503976428773366259212318173449861350877 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G025082E0AtanDown ^ 2)) * q11EdgeS002G025082E0AtanH3)) = N3.frac (135470684782657415987655831798230541503976428773366259212318173449861350877) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135470684782657415987655831798230541503976428773366259212318173449861350877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135470684782657415987655831798230541503976428773366259212318173449861350877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G025082E0AtanDown ^ 2)) * q11EdgeS002G025082E0AtanH3)) = q11EdgeS002G025082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G025082E0AtanDown ^ 2) 2 3 q11EdgeS002G025082E0AtanH3 q11EdgeS002G025082E0AtanH2 q11EdgeS002G025082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_813bbee609361d12 : q11EdgeS002G025082E0AtanH1 = N3.frac (163885306688228362386000910281557302161042466982746206220148674531680277839049177158373043750291477) (((231 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G025082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082E0AtanH1_exact : hsum (-q11EdgeS002G025082E0AtanDown ^ 2) 1 5 = q11EdgeS002G025082E0AtanH1 := by
  have hBridge1 : q11EdgeS002G025082E0AtanDown = N3.frac (84886279425) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (84886279425 : Int) * (84886279425 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7205680434619178330625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G025082E0AtanDown * q11EdgeS002G025082E0AtanDown) = N3.frac (7205680434619178330625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082E0AtanDown ^ 2) = (q11EdgeS002G025082E0AtanDown * q11EdgeS002G025082E0AtanDown) := pow_two q11EdgeS002G025082E0AtanDown
  have hBridge8 : (q11EdgeS002G025082E0AtanDown ^ 2) = N3.frac (7205680434619178330625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G025082E0AtanDown ^ 2)) = N3.frac (-7205680434619178330625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7205680434619178330625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G025082E0AtanH1 = N3.frac (163885306688228362386000910281557302161042466982746206220148674531680277839049177158373043750291477) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_813bbee609361d12
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G025082E0AtanH2 = N3.frac (135470684782657415987655831798230541503976428773366259212318173449861350877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d36bdee519dde575
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-7205680434619178330625 : Int) * (135470684782657415987655831798230541503976428773366259212318173449861350877 : Int) * (((77 * 2 ^ 320 : Nat) : Int) : Int) = (-195231692560571319471920364499403554455260412905352355257843090210213682020048397798345647941625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G025082E0AtanDown ^ 2)) * q11EdgeS002G025082E0AtanH2) = N3.frac (-195231692560571319471920364499403554455260412905352355257843090210213682020048397798345647941625) (((77 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 320 : Nat) : Int) + (-195231692560571319471920364499403554455260412905352355257843090210213682020048397798345647941625 : Int) * 3) * (((231 * 2 ^ 320 : Nat) : Int) : Int) = (163885306688228362386000910281557302161042466982746206220148674531680277839049177158373043750291477 : Int) * 3 * ((77 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G025082E0AtanDown ^ 2)) * q11EdgeS002G025082E0AtanH2)) = N3.frac (163885306688228362386000910281557302161042466982746206220148674531680277839049177158373043750291477) (((231 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (163885306688228362386000910281557302161042466982746206220148674531680277839049177158373043750291477 : Int) * ((231 * 2 ^ 320 : Nat) : Int) = (163885306688228362386000910281557302161042466982746206220148674531680277839049177158373043750291477 : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G025082E0AtanDown ^ 2)) * q11EdgeS002G025082E0AtanH2)) = q11EdgeS002G025082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G025082E0AtanDown ^ 2) 1 4 q11EdgeS002G025082E0AtanH2 q11EdgeS002G025082E0AtanH1 q11EdgeS002G025082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_7949d676444d9625 : q11EdgeS002G025082E0AtanH0 = N3.frac (198439605563383651176979825677737598167144174491030871043505982827866731449061987751441856531712378827202488713872881795577) (((77 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G025082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082E0AtanH0_exact : hsum (-q11EdgeS002G025082E0AtanDown ^ 2) 0 6 = q11EdgeS002G025082E0AtanH0 := by
  have hBridge1 : q11EdgeS002G025082E0AtanDown = N3.frac (84886279425) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (84886279425 : Int) * (84886279425 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7205680434619178330625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G025082E0AtanDown * q11EdgeS002G025082E0AtanDown) = N3.frac (7205680434619178330625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082E0AtanDown ^ 2) = (q11EdgeS002G025082E0AtanDown * q11EdgeS002G025082E0AtanDown) := pow_two q11EdgeS002G025082E0AtanDown
  have hBridge8 : (q11EdgeS002G025082E0AtanDown ^ 2) = N3.frac (7205680434619178330625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G025082E0AtanDown ^ 2)) = N3.frac (-7205680434619178330625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7205680434619178330625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G025082E0AtanH0 = N3.frac (198439605563383651176979825677737598167144174491030871043505982827866731449061987751441856531712378827202488713872881795577) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7949d676444d9625
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G025082E0AtanH1 = N3.frac (163885306688228362386000910281557302161042466982746206220148674531680277839049177158373043750291477) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_813bbee609361d12
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-7205680434619178330625 : Int) * (163885306688228362386000910281557302161042466982746206220148674531680277839049177158373043750291477 : Int) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (-393635049308310226525950566494316156243171556819339444454787625763135446234784235040835670858234193362055528028675194375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G025082E0AtanDown ^ 2)) * q11EdgeS002G025082E0AtanH1) = N3.frac (-393635049308310226525950566494316156243171556819339444454787625763135446234784235040835670858234193362055528028675194375) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 400 : Nat) : Int) + (-393635049308310226525950566494316156243171556819339444454787625763135446234784235040835670858234193362055528028675194375 : Int) * 1) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (198439605563383651176979825677737598167144174491030871043505982827866731449061987751441856531712378827202488713872881795577 : Int) * 1 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G025082E0AtanDown ^ 2)) * q11EdgeS002G025082E0AtanH1)) = N3.frac (198439605563383651176979825677737598167144174491030871043505982827866731449061987751441856531712378827202488713872881795577) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (198439605563383651176979825677737598167144174491030871043505982827866731449061987751441856531712378827202488713872881795577 : Int) * ((77 * 2 ^ 400 : Nat) : Int) = (198439605563383651176979825677737598167144174491030871043505982827866731449061987751441856531712378827202488713872881795577 : Int) * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G025082E0AtanDown ^ 2)) * q11EdgeS002G025082E0AtanH1)) = q11EdgeS002G025082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G025082E0AtanDown ^ 2) 0 5 q11EdgeS002G025082E0AtanH1 q11EdgeS002G025082E0AtanH0 q11EdgeS002G025082E0AtanH1_exact hBridge33
theorem q11EdgeS002G025082E0AtanP0_exact : (q11EdgeS002G025082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G025082E0AtanP0 := by
  have hBridge1 : q11EdgeS002G025082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G025082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_fa432988dc72490f : q11EdgeS002G025082E0AtanP1 = N3.frac (7205680434619178330625) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G025082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082E0AtanP1_exact : (q11EdgeS002G025082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G025082E0AtanP1 := by
  have hBridge1 : q11EdgeS002G025082E0AtanP1 = N3.frac (7205680434619178330625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fa432988dc72490f
  have hBridge2 : q11EdgeS002G025082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G025082E0AtanDown = N3.frac (84886279425) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (84886279425 : Int) * (84886279425 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7205680434619178330625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G025082E0AtanDown * q11EdgeS002G025082E0AtanDown) = N3.frac (7205680434619178330625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082E0AtanDown ^ 2) = (q11EdgeS002G025082E0AtanDown * q11EdgeS002G025082E0AtanDown) := pow_two q11EdgeS002G025082E0AtanDown
  have hBridge10 : (q11EdgeS002G025082E0AtanDown ^ 2) = N3.frac (7205680434619178330625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (7205680434619178330625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7205680434619178330625 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G025082E0AtanP0 * (q11EdgeS002G025082E0AtanDown ^ 2)) = N3.frac (7205680434619178330625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7205680434619178330625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (7205680434619178330625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G025082E0AtanP0 * (q11EdgeS002G025082E0AtanDown ^ 2)) = q11EdgeS002G025082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082E0AtanDown ^ 2) 0 q11EdgeS002G025082E0AtanP0 q11EdgeS002G025082E0AtanP1 q11EdgeS002G025082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_63ff192682a09ff9 : q11EdgeS002G025082E0AtanP2 = N3.frac (51921830525853630720666072787615561812890625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G025082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082E0AtanP2_exact : (q11EdgeS002G025082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G025082E0AtanP2 := by
  have hBridge1 : q11EdgeS002G025082E0AtanP2 = N3.frac (51921830525853630720666072787615561812890625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_63ff192682a09ff9
  have hBridge2 : q11EdgeS002G025082E0AtanP1 = N3.frac (7205680434619178330625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fa432988dc72490f
  have hBridge3 : q11EdgeS002G025082E0AtanDown = N3.frac (84886279425) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (84886279425 : Int) * (84886279425 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7205680434619178330625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G025082E0AtanDown * q11EdgeS002G025082E0AtanDown) = N3.frac (7205680434619178330625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082E0AtanDown ^ 2) = (q11EdgeS002G025082E0AtanDown * q11EdgeS002G025082E0AtanDown) := pow_two q11EdgeS002G025082E0AtanDown
  have hBridge10 : (q11EdgeS002G025082E0AtanDown ^ 2) = N3.frac (7205680434619178330625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7205680434619178330625 : Int) * (7205680434619178330625 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (51921830525853630720666072787615561812890625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G025082E0AtanP1 * (q11EdgeS002G025082E0AtanDown ^ 2)) = N3.frac (51921830525853630720666072787615561812890625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (51921830525853630720666072787615561812890625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (51921830525853630720666072787615561812890625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G025082E0AtanP1 * (q11EdgeS002G025082E0AtanDown ^ 2)) = q11EdgeS002G025082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082E0AtanDown ^ 2) 1 q11EdgeS002G025082E0AtanP1 q11EdgeS002G025082E0AtanP2 q11EdgeS002G025082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_610dfcefe56e28cb : q11EdgeS002G025082E0AtanP3 = N3.frac (374132118349756310379757057106058525905774089282108365793212890625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G025082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082E0AtanP3_exact : (q11EdgeS002G025082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G025082E0AtanP3 := by
  have hBridge1 : q11EdgeS002G025082E0AtanP3 = N3.frac (374132118349756310379757057106058525905774089282108365793212890625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_610dfcefe56e28cb
  have hBridge2 : q11EdgeS002G025082E0AtanP2 = N3.frac (51921830525853630720666072787615561812890625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_63ff192682a09ff9
  have hBridge3 : q11EdgeS002G025082E0AtanDown = N3.frac (84886279425) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (84886279425 : Int) * (84886279425 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7205680434619178330625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G025082E0AtanDown * q11EdgeS002G025082E0AtanDown) = N3.frac (7205680434619178330625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082E0AtanDown ^ 2) = (q11EdgeS002G025082E0AtanDown * q11EdgeS002G025082E0AtanDown) := pow_two q11EdgeS002G025082E0AtanDown
  have hBridge10 : (q11EdgeS002G025082E0AtanDown ^ 2) = N3.frac (7205680434619178330625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (51921830525853630720666072787615561812890625 : Int) * (7205680434619178330625 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (374132118349756310379757057106058525905774089282108365793212890625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G025082E0AtanP2 * (q11EdgeS002G025082E0AtanDown ^ 2)) = N3.frac (374132118349756310379757057106058525905774089282108365793212890625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (374132118349756310379757057106058525905774089282108365793212890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (374132118349756310379757057106058525905774089282108365793212890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G025082E0AtanP2 * (q11EdgeS002G025082E0AtanDown ^ 2)) = q11EdgeS002G025082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082E0AtanDown ^ 2) 2 q11EdgeS002G025082E0AtanP2 q11EdgeS002G025082E0AtanP3 q11EdgeS002G025082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_95fb9b2ecd8687ae : q11EdgeS002G025082E0AtanP4 = N3.frac (2695876485155465914844443578199043917390110594408142874313944578585332942822418212890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G025082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082E0AtanP4_exact : (q11EdgeS002G025082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G025082E0AtanP4 := by
  have hBridge1 : q11EdgeS002G025082E0AtanP4 = N3.frac (2695876485155465914844443578199043917390110594408142874313944578585332942822418212890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_95fb9b2ecd8687ae
  have hBridge2 : q11EdgeS002G025082E0AtanP3 = N3.frac (374132118349756310379757057106058525905774089282108365793212890625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_610dfcefe56e28cb
  have hBridge3 : q11EdgeS002G025082E0AtanDown = N3.frac (84886279425) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (84886279425 : Int) * (84886279425 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7205680434619178330625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G025082E0AtanDown * q11EdgeS002G025082E0AtanDown) = N3.frac (7205680434619178330625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082E0AtanDown ^ 2) = (q11EdgeS002G025082E0AtanDown * q11EdgeS002G025082E0AtanDown) := pow_two q11EdgeS002G025082E0AtanDown
  have hBridge10 : (q11EdgeS002G025082E0AtanDown ^ 2) = N3.frac (7205680434619178330625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (374132118349756310379757057106058525905774089282108365793212890625 : Int) * (7205680434619178330625 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (2695876485155465914844443578199043917390110594408142874313944578585332942822418212890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G025082E0AtanP3 * (q11EdgeS002G025082E0AtanDown ^ 2)) = N3.frac (2695876485155465914844443578199043917390110594408142874313944578585332942822418212890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2695876485155465914844443578199043917390110594408142874313944578585332942822418212890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (2695876485155465914844443578199043917390110594408142874313944578585332942822418212890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G025082E0AtanP3 * (q11EdgeS002G025082E0AtanDown ^ 2)) = q11EdgeS002G025082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082E0AtanDown ^ 2) 3 q11EdgeS002G025082E0AtanP3 q11EdgeS002G025082E0AtanP4 q11EdgeS002G025082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_cadc7e70b3a0e258 : q11EdgeS002G025082E0AtanP5 = N3.frac (19425624443234660492398271223793270694350917911963534004450271988096906381798375228837826629414463043212890625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G025082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082E0AtanP5_exact : (q11EdgeS002G025082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G025082E0AtanP5 := by
  have hBridge1 : q11EdgeS002G025082E0AtanP5 = N3.frac (19425624443234660492398271223793270694350917911963534004450271988096906381798375228837826629414463043212890625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cadc7e70b3a0e258
  have hBridge2 : q11EdgeS002G025082E0AtanP4 = N3.frac (2695876485155465914844443578199043917390110594408142874313944578585332942822418212890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_95fb9b2ecd8687ae
  have hBridge3 : q11EdgeS002G025082E0AtanDown = N3.frac (84886279425) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (84886279425 : Int) * (84886279425 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7205680434619178330625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G025082E0AtanDown * q11EdgeS002G025082E0AtanDown) = N3.frac (7205680434619178330625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082E0AtanDown ^ 2) = (q11EdgeS002G025082E0AtanDown * q11EdgeS002G025082E0AtanDown) := pow_two q11EdgeS002G025082E0AtanDown
  have hBridge10 : (q11EdgeS002G025082E0AtanDown ^ 2) = N3.frac (7205680434619178330625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2695876485155465914844443578199043917390110594408142874313944578585332942822418212890625 : Int) * (7205680434619178330625 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (19425624443234660492398271223793270694350917911963534004450271988096906381798375228837826629414463043212890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G025082E0AtanP4 * (q11EdgeS002G025082E0AtanDown ^ 2)) = N3.frac (19425624443234660492398271223793270694350917911963534004450271988096906381798375228837826629414463043212890625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19425624443234660492398271223793270694350917911963534004450271988096906381798375228837826629414463043212890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (19425624443234660492398271223793270694350917911963534004450271988096906381798375228837826629414463043212890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G025082E0AtanP4 * (q11EdgeS002G025082E0AtanDown ^ 2)) = q11EdgeS002G025082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082E0AtanDown ^ 2) 4 q11EdgeS002G025082E0AtanP4 q11EdgeS002G025082E0AtanP5 q11EdgeS002G025082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f85d563fcadcef0f : q11EdgeS002G025082E0AtanP6 = N3.frac (139974841980876062494817260851534207982134296656812707468026985491359099941671328483635826762185123078349240221471846103668212890625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G025082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082E0AtanP6_exact : (q11EdgeS002G025082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G025082E0AtanP6 := by
  have hBridge1 : q11EdgeS002G025082E0AtanP6 = N3.frac (139974841980876062494817260851534207982134296656812707468026985491359099941671328483635826762185123078349240221471846103668212890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f85d563fcadcef0f
  have hBridge2 : q11EdgeS002G025082E0AtanP5 = N3.frac (19425624443234660492398271223793270694350917911963534004450271988096906381798375228837826629414463043212890625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cadc7e70b3a0e258
  have hBridge3 : q11EdgeS002G025082E0AtanDown = N3.frac (84886279425) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (84886279425 : Int) * (84886279425 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7205680434619178330625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G025082E0AtanDown * q11EdgeS002G025082E0AtanDown) = N3.frac (7205680434619178330625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082E0AtanDown ^ 2) = (q11EdgeS002G025082E0AtanDown * q11EdgeS002G025082E0AtanDown) := pow_two q11EdgeS002G025082E0AtanDown
  have hBridge10 : (q11EdgeS002G025082E0AtanDown ^ 2) = N3.frac (7205680434619178330625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (19425624443234660492398271223793270694350917911963534004450271988096906381798375228837826629414463043212890625 : Int) * (7205680434619178330625 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (139974841980876062494817260851534207982134296656812707468026985491359099941671328483635826762185123078349240221471846103668212890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G025082E0AtanP5 * (q11EdgeS002G025082E0AtanDown ^ 2)) = N3.frac (139974841980876062494817260851534207982134296656812707468026985491359099941671328483635826762185123078349240221471846103668212890625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (139974841980876062494817260851534207982134296656812707468026985491359099941671328483635826762185123078349240221471846103668212890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (139974841980876062494817260851534207982134296656812707468026985491359099941671328483635826762185123078349240221471846103668212890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G025082E0AtanP5 * (q11EdgeS002G025082E0AtanDown ^ 2)) = q11EdgeS002G025082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082E0AtanDown ^ 2) 5 q11EdgeS002G025082E0AtanP5 q11EdgeS002G025082E0AtanP6 q11EdgeS002G025082E0AtanP5_exact hBridge19
def q11EdgeS002G025082E0AtanSeries : QI := ⟨((264733474365470868320137160100684199139629975984960685007733633235355011491482818138788169275290944600590148658468075300067123287028637057485303372278580650675 : Rat) / (1001 * 2 ^ 520)), ((264733474368597568438309992589653051205028254749732714246207607808574694953401169678486777103924411632095597385463767900664720467981001974065557238899962273101 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS002G025082E0AtanShifted : QI := ⟨((264733474365470868320137160100684199139629975984960685007733633235355011491482818138788169275290944600590148658468075300067123287028637057485303372278580650675 : Rat) / (1001 * 2 ^ 520)), ((264733474368597568438309992589653051205028254749732714246207607808574694953401169678486777103924411632095597385463767900664720467981001974065557238899962273101 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS002G025082E0AtanPositive : QI := ⟨((489450225779289774807208179585756711365394799887926029804140832812722101800199560727702905723734902850851767884634608179120154226599577433062749168209464040146813778200249923 : Rat) / (95462799072265625 * 2 ^ 520)), ((489450225779587960168627093296679496445078150023202177242637492703071328298701147293322415386848125097207030090497700851890490492183526118119259296382402627675706915731388861 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS002G025082E0AtanValue : QI := ⟨((410597649551 : Rat) / 274877906944), ((821195299103 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_3d018fc2633d8fca : q11EdgeS002G025082E0AtanSeries.lo = N3.frac (264733474365470868320137160100684199139629975984960685007733633235355011491482818138788169275290944600590148658468075300067123287028637057485303372278580650675) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G025082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_18464d4d83ecf126 : q11EdgeS002G025082E0AtanSeries.hi = N3.frac (264733474368597568438309992589653051205028254749732714246207607808574694953401169678486777103924411632095597385463767900664720467981001974065557238899962273101) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G025082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082E0AtanSeries_exact : atser q11EdgeS002G025082E0AtanRatio = q11EdgeS002G025082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G025082E0AtanRatio q11EdgeS002G025082E0AtanDown q11EdgeS002G025082E0AtanUp q11EdgeS002G025082E0AtanH0 q11EdgeS002G025082E0AtanP6 q11EdgeS002G025082E0AtanSeries
    q11EdgeS002G025082E0AtanDown_exact q11EdgeS002G025082E0AtanUp_exact q11EdgeS002G025082E0AtanH0_exact q11EdgeS002G025082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G025082E0AtanDown = N3.frac (84886279425) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G025082E0AtanUp = N3.frac (42443139713) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G025082E0AtanH0 = N3.frac (198439605563383651176979825677737598167144174491030871043505982827866731449061987751441856531712378827202488713872881795577) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7949d676444d9625
  have hBridge7 : q11EdgeS002G025082E0AtanP6 = N3.frac (139974841980876062494817260851534207982134296656812707468026985491359099941671328483635826762185123078349240221471846103668212890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f85d563fcadcef0f
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (84886279425 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 84886279425 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G025082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (84886279425 : Int) * (198439605563383651176979825677737598167144174491030871043505982827866731449061987751441856531712378827202488713872881795577 : Int) * (((77 * 2 ^ 440 : Nat) : Int) : Int) = (16844799806840169162285839610068223759844568250106603675700190189985547042446511046414820880191698362857364248021222318029344951103225 : Int) * 1099511627776 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G025082E0AtanDown * q11EdgeS002G025082E0AtanH0) = N3.frac (16844799806840169162285839610068223759844568250106603675700190189985547042446511046414820880191698362857364248021222318029344951103225) (((77 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (84886279425 : Int) * (139974841980876062494817260851534207982134296656812707468026985491359099941671328483635826762185123078349240221471846103668212890625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (11881943548858865947228820618956446218717517313886046816021722943859929480665213591172872330475739381206769773176308013126577436923980712890625 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G025082E0AtanDown * q11EdgeS002G025082E0AtanP6) = N3.frac (11881943548858865947228820618956446218717517313886046816021722943859929480665213591172872330475739381206769773176308013126577436923980712890625) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11881943548858865947228820618956446218717517313886046816021722943859929480665213591172872330475739381206769773176308013126577436923980712890625 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (11881943548858865947228820618956446218717517313886046816021722943859929480665213591172872330475739381206769773176308013126577436923980712890625 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G025082E0AtanDown * q11EdgeS002G025082E0AtanP6) / (13 : Rat)) = N3.frac (11881943548858865947228820618956446218717517313886046816021722943859929480665213591172872330475739381206769773176308013126577436923980712890625) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : ((16844799806840169162285839610068223759844568250106603675700190189985547042446511046414820880191698362857364248021222318029344951103225 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (11881943548858865947228820618956446218717517313886046816021722943859929480665213591172872330475739381206769773176308013126577436923980712890625 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (264733474365470868320137160100684199139629975984960685007733633235355011491482818138788169275290944600590148658468075300067123287028637057485303372278580650675 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G025082E0AtanDown * q11EdgeS002G025082E0AtanH0) - ((q11EdgeS002G025082E0AtanDown * q11EdgeS002G025082E0AtanP6) / (13 : Rat))) = N3.frac (264733474365470868320137160100684199139629975984960685007733633235355011491482818138788169275290944600590148658468075300067123287028637057485303372278580650675) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt37 : ((16844799806840169162285839610068223759844568250106603675700190189985547042446511046414820880191698362857364248021222318029344951103225 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (11881943548858865947228820618956446218717517313886046816021722943859929480665213591172872330475739381206769773176308013126577436923980712890625 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (264733474365472698139443684366040072378005295277678367505399971686564678836816172567928191718183985222929041922332781142612192438462658550410589665308365806925 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G025082E0AtanDown * q11EdgeS002G025082E0AtanH0) + ((q11EdgeS002G025082E0AtanDown * q11EdgeS002G025082E0AtanP6) / (13 : Rat))) = N3.frac (264733474365472698139443684366040072378005295277678367505399971686564678836816172567928191718183985222929041922332781142612192438462658550410589665308365806925) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((42443139713 : Int) * 1099511627776 - (84886279425 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G025082E0AtanUp - q11EdgeS002G025082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt47 : ((264733474365472698139443684366040072378005295277678367505399971686564678836816172567928191718183985222929041922332781142612192438462658550410589665308365806925 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 520 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (264733474368597568438309992589653051205028254749732714246207607808574694953401169678486777103924411632095597385463767900664720467981001974065557238899962273101 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G025082E0AtanDown * q11EdgeS002G025082E0AtanH0) + ((q11EdgeS002G025082E0AtanDown * q11EdgeS002G025082E0AtanP6) / (13 : Rat))) + (q11EdgeS002G025082E0AtanUp - q11EdgeS002G025082E0AtanDown)) = N3.frac (264733474368597568438309992589653051205028254749732714246207607808574694953401169678486777103924411632095597385463767900664720467981001974065557238899962273101) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G025082E0AtanSeries.lo = N3.frac (264733474365470868320137160100684199139629975984960685007733633235355011491482818138788169275290944600590148658468075300067123287028637057485303372278580650675) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3d018fc2633d8fca
  have hBridge52 : q11EdgeS002G025082E0AtanSeries.hi = N3.frac (264733474368597568438309992589653051205028254749732714246207607808574694953401169678486777103924411632095597385463767900664720467981001974065557238899962273101) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_18464d4d83ecf126
  have hInt53 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt54 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (264733474365470868320137160100684199139629975984960685007733633235355011491482818138788169275290944600590148658468075300067123287028637057485303372278580650675 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (264733474365470868320137160100684199139629975984960685007733633235355011491482818138788169275290944600590148658468075300067123287028637057485303372278580650675 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G025082E0AtanDown * q11EdgeS002G025082E0AtanH0) - ((q11EdgeS002G025082E0AtanDown * q11EdgeS002G025082E0AtanP6) / (13 : Rat))) = q11EdgeS002G025082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt58 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (264733474368597568438309992589653051205028254749732714246207607808574694953401169678486777103924411632095597385463767900664720467981001974065557238899962273101 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (264733474368597568438309992589653051205028254749732714246207607808574694953401169678486777103924411632095597385463767900664720467981001974065557238899962273101 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G025082E0AtanDown * q11EdgeS002G025082E0AtanH0) + ((q11EdgeS002G025082E0AtanDown * q11EdgeS002G025082E0AtanP6) / (13 : Rat))) + (q11EdgeS002G025082E0AtanUp - q11EdgeS002G025082E0AtanDown)) = q11EdgeS002G025082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_a36780de8909c9e8 : q11EdgeS002G025082E0AtanShifted.lo = N3.frac (264733474365470868320137160100684199139629975984960685007733633235355011491482818138788169275290944600590148658468075300067123287028637057485303372278580650675) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G025082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f0264368d95357f8 : q11EdgeS002G025082E0AtanShifted.hi = N3.frac (264733474368597568438309992589653051205028254749732714246207607808574694953401169678486777103924411632095597385463767900664720467981001974065557238899962273101) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G025082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082E0AtanShifted_exact : atanS q11EdgeS002G025082E0AtanReduced = q11EdgeS002G025082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G025082E0AtanReduced q11EdgeS002G025082E0AtanRatio q11EdgeS002G025082E0AtanIndex q11EdgeS002G025082E0AtanSeries q11EdgeS002G025082E0AtanShifted
    q11EdgeS002G025082E0AtanIndex_exact q11EdgeS002G025082E0AtanRatio_exact q11EdgeS002G025082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G025082E0AtanSeries.lo = N3.frac (264733474365470868320137160100684199139629975984960685007733633235355011491482818138788169275290944600590148658468075300067123287028637057485303372278580650675) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3d018fc2633d8fca
  have hBridge5 : q11EdgeS002G025082E0AtanSeries.hi = N3.frac (264733474368597568438309992589653051205028254749732714246207607808574694953401169678486777103924411632095597385463767900664720467981001974065557238899962273101) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_18464d4d83ecf126
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt8 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt9 : ((0 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (264733474365470868320137160100684199139629975984960685007733633235355011491482818138788169275290944600590148658468075300067123287028637057485303372278580650675 : Int) * 1) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (264733474365470868320137160100684199139629975984960685007733633235355011491482818138788169275290944600590148658468075300067123287028637057485303372278580650675 : Int) * 1 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G025082E0AtanSeries.lo) = N3.frac (264733474365470868320137160100684199139629975984960685007733633235355011491482818138788169275290944600590148658468075300067123287028637057485303372278580650675) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt13 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt14 : ((0 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (264733474368597568438309992589653051205028254749732714246207607808574694953401169678486777103924411632095597385463767900664720467981001974065557238899962273101 : Int) * 1) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (264733474368597568438309992589653051205028254749732714246207607808574694953401169678486777103924411632095597385463767900664720467981001974065557238899962273101 : Int) * 1 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G025082E0AtanSeries.hi) = N3.frac (264733474368597568438309992589653051205028254749732714246207607808574694953401169678486777103924411632095597385463767900664720467981001974065557238899962273101) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G025082E0AtanShifted.lo = N3.frac (264733474365470868320137160100684199139629975984960685007733633235355011491482818138788169275290944600590148658468075300067123287028637057485303372278580650675) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a36780de8909c9e8
  have hBridge17 : q11EdgeS002G025082E0AtanShifted.hi = N3.frac (264733474368597568438309992589653051205028254749732714246207607808574694953401169678486777103924411632095597385463767900664720467981001974065557238899962273101) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f0264368d95357f8
  have hInt18 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt19 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt20 : (264733474365470868320137160100684199139629975984960685007733633235355011491482818138788169275290944600590148658468075300067123287028637057485303372278580650675 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (264733474365470868320137160100684199139629975984960685007733633235355011491482818138788169275290944600590148658468075300067123287028637057485303372278580650675 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G025082E0AtanSeries.lo) = q11EdgeS002G025082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt23 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt24 : (264733474368597568438309992589653051205028254749732714246207607808574694953401169678486777103924411632095597385463767900664720467981001974065557238899962273101 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (264733474368597568438309992589653051205028254749732714246207607808574694953401169678486777103924411632095597385463767900664720467981001974065557238899962273101 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G025082E0AtanSeries.hi) = q11EdgeS002G025082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G025082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_51a4bca64e51c2ab : q11EdgeS002G025082E0AtanPositive.lo = N3.frac (489450225779289774807208179585756711365394799887926029804140832812722101800199560727702905723734902850851767884634608179120154226599577433062749168209464040146813778200249923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G025082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d33730fb46d8bb7c : q11EdgeS002G025082E0AtanPositive.hi = N3.frac (489450225779587960168627093296679496445078150023202177242637492703071328298701147293322415386848125097207030090497700851890490492183526118119259296382402627675706915731388861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G025082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082E0AtanPositive_exact : atanP q11EdgeS002G025082E0AtanMagnitude = q11EdgeS002G025082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G025082E0AtanMagnitude q11EdgeS002G025082E0AtanReduced q11EdgeS002G025082E0AtanShifted q11EdgeS002G025082E0AtanPositive
    q11EdgeS002G025082E0AtanReduced_exact q11EdgeS002G025082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G025082E0AtanMagnitude = N3.frac (12027061178291555287001) (928532677650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (928532677650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 928532677649999999999 rfl
  have hInt7 : (1 : Int) * 928532677650000000000 < (12027061178291555287001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11098528500641555287000 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G025082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G025082E0AtanShifted.lo = N3.frac (264733474365470868320137160100684199139629975984960685007733633235355011491482818138788169275290944600590148658468075300067123287028637057485303372278580650675) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a36780de8909c9e8
  have hBridge24 : q11EdgeS002G025082E0AtanShifted.hi = N3.frac (264733474368597568438309992589653051205028254749732714246207607808574694953401169678486777103924411632095597385463767900664720467981001974065557238899962273101) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f0264368d95357f8
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) - (264733474368597568438309992589653051205028254749732714246207607808574694953401169678486777103924411632095597385463767900664720467981001974065557238899962273101 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (489450225779289774807208179585756711365394799887926029804140832812722101800199560727702905723734902850851767884634608179120154226599577433062749168209464040146813778200249923 : Int) * 100000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G025082E0AtanShifted.hi) = N3.frac (489450225779289774807208179585756711365394799887926029804140832812722101800199560727702905723734902850851767884634608179120154226599577433062749168209464040146813778200249923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) - (264733474365470868320137160100684199139629975984960685007733633235355011491482818138788169275290944600590148658468075300067123287028637057485303372278580650675 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (489450225779587960168627093296679496445078150023202177242637492703071328298701147293322415386848125097207030090497700851890490492183526118119259296382402627675706915731388861 : Int) * 200000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G025082E0AtanShifted.lo) = N3.frac (489450225779587960168627093296679496445078150023202177242637492703071328298701147293322415386848125097207030090497700851890490492183526118119259296382402627675706915731388861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G025082E0AtanPositive.lo = N3.frac (489450225779289774807208179585756711365394799887926029804140832812722101800199560727702905723734902850851767884634608179120154226599577433062749168209464040146813778200249923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_51a4bca64e51c2ab
  have hBridge46 : q11EdgeS002G025082E0AtanPositive.hi = N3.frac (489450225779587960168627093296679496445078150023202177242637492703071328298701147293322415386848125097207030090497700851890490492183526118119259296382402627675706915731388861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d33730fb46d8bb7c
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (489450225779289774807208179585756711365394799887926029804140832812722101800199560727702905723734902850851767884634608179120154226599577433062749168209464040146813778200249923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (489450225779289774807208179585756711365394799887926029804140832812722101800199560727702905723734902850851767884634608179120154226599577433062749168209464040146813778200249923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G025082E0AtanShifted.hi) = q11EdgeS002G025082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (489450225779587960168627093296679496445078150023202177242637492703071328298701147293322415386848125097207030090497700851890490492183526118119259296382402627675706915731388861 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (489450225779587960168627093296679496445078150023202177242637492703071328298701147293322415386848125097207030090497700851890490492183526118119259296382402627675706915731388861 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G025082E0AtanShifted.lo) = q11EdgeS002G025082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G025082E0AtanValue_exact : atanI q11EdgeS002G025082E0AtanArgument = q11EdgeS002G025082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G025082E0AtanArgument q11EdgeS002G025082E0AtanMagnitude q11EdgeS002G025082E0AtanPositive q11EdgeS002G025082E0AtanValue
    q11EdgeS002G025082E0AtanMagnitude_exact q11EdgeS002G025082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G025082E0AtanArgument = N3.frac (12027061178291555287001) (928532677650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (928532677650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 928532677649999999999 rfl
  have hInt7 : (0 : Int) * 928532677650000000000 ≤ (12027061178291555287001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12027061178291555287001 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G025082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G025082E0AtanPositive.lo = N3.frac (489450225779289774807208179585756711365394799887926029804140832812722101800199560727702905723734902850851767884634608179120154226599577433062749168209464040146813778200249923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_51a4bca64e51c2ab
  have hBridge10 : q11EdgeS002G025082E0AtanPositive.hi = N3.frac (489450225779587960168627093296679496445078150023202177242637492703071328298701147293322415386848125097207030090497700851890490492183526118119259296382402627675706915731388861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d33730fb46d8bb7c
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1642390598204 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (489450225779289774807208179585756711365394799887926029804140832812722101800199560727702905723734902850851767884634608179120154226599577433062749168209464040146813778200249923 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 261863262825097176601816834193816282918081555058254516229452191554230773023978197311742149184908191050452393544282046759403549065220178352115789930782160888901416527748661248 rfl
  have hInt13 : (489450225779289774807208179585756711365394799887926029804140832812722101800199560727702905723734902850851767884634608179120154226599577433062749168209464040146813778200249923 : Int) * 1099511627776 < ((1642390598204 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 65803137025306624586503454458626392218804313750656269197825274392192219996129725632073187056914815080351363536886716348619098315022949492522395680914376711098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS002G025082E0AtanPositive.lo) = N3.frac (1642390598204) 1099511627776 := root129_rdn_cert (1642390598204 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1642390598206 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (489450225779587960168627093296679496445078150023202177242637492703071328298701147293322415386848125097207030090497700851890490492183526118119259296382402627675706915731388861 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 262055135087378058743892679551419781663622355616979093179102426077800049686750781920507188821614816071470072102364222430473367569115268080735707526261170367319828135344603135 rfl
  have hInt17 : (489450225779587960168627093296679496445078150023202177242637492703071328298701147293322415386848125097207030090497700851890490492183526118119259296382402627675706915731388861 : Int) * 1099511627776 ≤ (1642390598206 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 65611264763025742444427609101022893473263513191931692248175039868622943333357141023308147420208190059333684978804540677549279811127859763902478085435367232680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS002G025082E0AtanPositive.hi) = N3.frac (1642390598206) 1099511627776 := root129_rup_cert (1642390598206 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G025082E0AtanValue.lo = N3.frac (410597649551) (274877906944) := rfl
  have hBridge20 : q11EdgeS002G025082E0AtanValue.hi = N3.frac (821195299103) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1642390598204 : Int) * 274877906944 = (410597649551 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G025082E0AtanPositive.lo) = q11EdgeS002G025082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1642390598206 : Int) * 549755813888 = (821195299103 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G025082E0AtanPositive.hi) = q11EdgeS002G025082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G025082E0 : EV := ⟨⟨((-6923186479 : Rat) / 274877906944), ((-13846372787 : Rat) / 549755813888)⟩, ⟨((1922249465581 : Rat) / 2199023255552), ((961124732933 : Rat) / 1099511627776)⟩, ⟨((410597649551 : Rat) / 274877906944), ((821195299103 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G025082E0AtU_exact : edge q11EdgeS002G025082E0U q11EdgeS002G025082Y = q11EdgeS002G025082E0 := by
  refine q11Edge082_exact q11EdgeS002G025082E0U q11EdgeS002G025082Y q11EdgeS002G025082E0LogArgument q11EdgeS002G025082E0AtanArgument q11EdgeS002G025082E0LogValue q11EdgeS002G025082E0AtanValue q11EdgeS002G025082E0
    q11EdgeS002G025082E0LogArgument_exact q11EdgeS002G025082E0AtanArgument_exact q11EdgeS002G025082E0LogValue_exact q11EdgeS002G025082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G025082E0U = N3.frac (12027061178291555287001) (5032881635875131245000) := rfl
  have hBridge5 : q11EdgeS002G025082Y = N3.frac (810945570000000) (4395529812991381) := rfl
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
  have hInt17 : 0 < (5032881635875131245000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5032881635875131244999 rfl
  have hInt18 : (0 : Int) * 5032881635875131245000 ≤ (12027061178291555287001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12027061178291555287001 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G025082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (4395529812991381 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4395529812991380 rfl
  have hInt22 : (0 : Int) * 4395529812991381 ≤ (810945570000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 810945570000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G025082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G025082E0LogValue.lo = N3.frac (1922249465581) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G025082E0LogValue.hi = N3.frac (961124732933) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1922249465581 : Int) * (2199023255552 : Int) = (1922249465581 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082E0LogValue.lo) = N3.frac (1922249465581) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (961124732933 : Int) * (1099511627776 : Int) = (961124732933 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082E0LogValue.hi) = N3.frac (961124732933) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G025082E0AtanValue.lo = N3.frac (410597649551) (274877906944) := rfl
  have hBridge37 : q11EdgeS002G025082E0AtanValue.hi = N3.frac (821195299103) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1922249465581 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-276773789971 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082E0LogValue.lo) - (1 : Rat)) = N3.frac (-276773789971) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5032881635875131245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11067423759730006546935174922240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (12027061178291555287001 : Int) * (-276773789971 : Int) * (11067423759730006546935174922240000 : Int) = (-3328775304528834707607349400466971 : Int) * 5032881635875131245000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G025082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082E0LogValue.lo) - (1 : Rat))) = N3.frac (-3328775304528834707607349400466971) (11067423759730006546935174922240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (4395529812991381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (9439328397695488662437888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (810945570000000 : Int) * (410597649551 : Int) * (9439328397695488662437888 : Int) = (2601346444967155773984375 : Int) * 4395529812991381 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS002G025082Y * q11EdgeS002G025082E0AtanValue.lo) = N3.frac (2601346444967155773984375) (9439328397695488662437888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11067423759730006546935174922240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (9439328397695488662437888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11067423759730006546935174922240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-3328775304528834707607349400466971 : Int) * 9439328397695488662437888 + (2601346444967155773984375 : Int) * 11067423759730006546935174922240000) * (11067423759730006546935174922240000 : Int) = (-278748624733743905726149400466971 : Int) * 11067423759730006546935174922240000 * 9439328397695488662437888 := rfl
  have hBridge57 : ((q11EdgeS002G025082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS002G025082Y * q11EdgeS002G025082E0AtanValue.lo)) = N3.frac (-278748624733743905726149400466971) (11067423759730006546935174922240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((961124732933 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-138386894843 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082E0LogValue.hi) - (1 : Rat)) = N3.frac (-138386894843) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5032881635875131245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5533711879865003273467587461120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (12027061178291555287001 : Int) * (-138386894843 : Int) * (5533711879865003273467587461120000 : Int) = (-1664387650550561135897128071835843 : Int) * 5032881635875131245000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G025082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082E0LogValue.hi) - (1 : Rat))) = N3.frac (-1664387650550561135897128071835843) (5533711879865003273467587461120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (4395529812991381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (18878656795390977324875776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (810945570000000 : Int) * (821195299103 : Int) * (18878656795390977324875776 : Int) = (5202692889940647060234375 : Int) * 4395529812991381 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G025082Y * q11EdgeS002G025082E0AtanValue.hi) = N3.frac (5202692889940647060234375) (18878656795390977324875776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5533711879865003273467587461120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (18878656795390977324875776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5533711879865003273467587461120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1664387650550561135897128071835843 : Int) * 18878656795390977324875776 + (5202692889940647060234375 : Int) * 5533711879865003273467587461120000) * (5533711879865003273467587461120000 : Int) = (-139374310651158669601228071835843 : Int) * 5533711879865003273467587461120000 * 18878656795390977324875776 := rfl
  have hBridge77 : ((q11EdgeS002G025082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS002G025082Y * q11EdgeS002G025082E0AtanValue.hi)) = N3.frac (-139374310651158669601228071835843) (5533711879865003273467587461120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11067423759730006546935174922240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-27692745916 : Int) * 11067423759730006546935174922240000 ≤ (-278748624733743905726149400466971 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1584367685613913048601598837653504 rfl
  have hInt80 : (-278748624733743905726149400466971 : Int) * 1099511627776 < ((-27692745916 : Int)+1) * 11067423759730006546935174922240000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9483056074116093498333576084586495 rfl
  have hBridge81 : (rdn ((q11EdgeS002G025082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS002G025082Y * q11EdgeS002G025082E0AtanValue.lo))) = N3.frac (-27692745916) 1099511627776 := root129_rdn_cert (-27692745916 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5533711879865003273467587461120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-27692745574 : Int)-1) * 5533711879865003273467587461120000 < (-139374310651158669601228071835843 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 243137684979201497002766952824831 rfl
  have hInt84 : (-139374310651158669601228071835843 : Int) * 1099511627776 ≤ (-27692745574 : Int) * 5533711879865003273467587461120000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5290574194885801776464820508295168 rfl
  have hBridge85 : (rup ((q11EdgeS002G025082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS002G025082Y * q11EdgeS002G025082E0AtanValue.hi))) = N3.frac (-27692745574) 1099511627776 := root129_rup_cert (-27692745574 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G025082E0.g.lo = N3.frac (-6923186479) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-27692745916 : Int) * 274877906944 = (-6923186479 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G025082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS002G025082Y * q11EdgeS002G025082E0AtanValue.lo))) = q11EdgeS002G025082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G025082E0.g.hi = N3.frac (-13846372787) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-27692745574 : Int) * 549755813888 = (-13846372787 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G025082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS002G025082Y * q11EdgeS002G025082E0AtanValue.hi))) = q11EdgeS002G025082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G025082E0.l.lo = N3.frac (1922249465581) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1922249465581 : Int) * 2199023255552 = (1922249465581 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082E0LogValue.lo) = q11EdgeS002G025082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G025082E0.l.hi = N3.frac (961124732933) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (961124732933 : Int) * 1099511627776 = (961124732933 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082E0LogValue.hi) = q11EdgeS002G025082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G025082E0.a.lo = N3.frac (410597649551) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (410597649551 : Int) * 274877906944 = (410597649551 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS002G025082E0AtanValue.lo = q11EdgeS002G025082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G025082E0.a.hi = N3.frac (821195299103) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (821195299103 : Int) * 549755813888 = (821195299103 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G025082E0AtanValue.hi = q11EdgeS002G025082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G025082E0_exact : edge (q11EdgeS002G025082X) q11EdgeS002G025082Y = q11EdgeS002G025082E0 := by
  rw [q11EdgeS002G025082E0U_exact]
  exact q11EdgeS002G025082E0AtU_exact

end Li2Lean.P0.Q11Data
end
