/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G024.Coordinates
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
def q11EdgeS002G024082P04U : Rat := ((82529608296534265451 : Rat) / 50322585762570245000)
def q11EdgeS002G024082P04LogArgument : Rat := ((6895719845454108550635517002564132233401 : Rat) / 2532362637831237526480028559360025000000)
def q11EdgeS002G024082P04AtanArgument : Rat := ((82529608296534265451 : Rat) / 9196934265000000000)
theorem q11EdgeS002G024082P04U_exact : q11EdgeS002G024082X - pinnedEdge 4 = q11EdgeS002G024082P04U := by
  have hBridge1 : q11EdgeS002G024082X = N3.frac (120271547618461949201) (50322585762570245000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (50322585762570245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (50322585762570245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((120271547618461949201 : Int) * 32 - (24 : Int) * 50322585762570245000) * (50322585762570245000 : Int) = (82529608296534265451 : Int) * 50322585762570245000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G024082X - pinnedEdge 4) = N3.frac (82529608296534265451) (50322585762570245000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G024082P04U = N3.frac (82529608296534265451) (50322585762570245000) := rfl
  have hInt9 : (50322585762570245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (50322585762570245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (82529608296534265451 : Int) * 50322585762570245000 = (82529608296534265451 : Int) * 50322585762570245000 := rfl
  have hBridge12 : (q11EdgeS002G024082X - pinnedEdge 4) = q11EdgeS002G024082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G024082P04LogArgument_exact : q11EdgeS002G024082P04U ^ 2 + q11EdgeS002G024082Y ^ 2 = q11EdgeS002G024082P04LogArgument := by
  have hBridge1 : q11EdgeS002G024082P04U = N3.frac (82529608296534265451) (50322585762570245000) := rfl
  have hInt2 : (50322585762570245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (50322585762570245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2532362637831237526480028559360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (82529608296534265451 : Int) * (82529608296534265451 : Int) * (2532362637831237526480028559360025000000 : Int) = (6811136245579377460410517002564132233401 : Int) * 50322585762570245000 * 50322585762570245000 := rfl
  have hBridge6 : (q11EdgeS002G024082P04U * q11EdgeS002G024082P04U) = N3.frac (6811136245579377460410517002564132233401) (2532362637831237526480028559360025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P04U ^ 2) = (q11EdgeS002G024082P04U * q11EdgeS002G024082P04U) := pow_two q11EdgeS002G024082P04U
  have hBridge8 : (q11EdgeS002G024082P04U ^ 2) = N3.frac (6811136245579377460410517002564132233401) (2532362637831237526480028559360025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082Y = N3.frac (1839386853000000) (10064517152514049) := rfl
  have hInt10 : (10064517152514049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10064517152514049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101294505513249501059201142374401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1839386853000000 : Int) * (1839386853000000 : Int) * (101294505513249501059201142374401 : Int) = (3383343994989243609000000000000 : Int) * 10064517152514049 * 10064517152514049 := rfl
  have hBridge14 : (q11EdgeS002G024082Y * q11EdgeS002G024082Y) = N3.frac (3383343994989243609000000000000) (101294505513249501059201142374401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G024082Y ^ 2) = (q11EdgeS002G024082Y * q11EdgeS002G024082Y) := pow_two q11EdgeS002G024082Y
  have hBridge16 : (q11EdgeS002G024082Y ^ 2) = N3.frac (3383343994989243609000000000000) (101294505513249501059201142374401) := hBridge15.trans hBridge14
  have hInt17 : (2532362637831237526480028559360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (101294505513249501059201142374401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2532362637831237526480028559360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((6811136245579377460410517002564132233401 : Int) * 101294505513249501059201142374401 + (3383343994989243609000000000000 : Int) * 2532362637831237526480028559360025000000) * (2532362637831237526480028559360025000000 : Int) = (6895719845454108550635517002564132233401 : Int) * 2532362637831237526480028559360025000000 * 101294505513249501059201142374401 := rfl
  have hBridge21 : ((q11EdgeS002G024082P04U ^ 2) + (q11EdgeS002G024082Y ^ 2)) = N3.frac (6895719845454108550635517002564132233401) (2532362637831237526480028559360025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G024082P04LogArgument = N3.frac (6895719845454108550635517002564132233401) (2532362637831237526480028559360025000000) := rfl
  have hInt23 : (2532362637831237526480028559360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2532362637831237526480028559360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6895719845454108550635517002564132233401 : Int) * 2532362637831237526480028559360025000000 = (6895719845454108550635517002564132233401 : Int) * 2532362637831237526480028559360025000000 := rfl
  have hBridge26 : ((q11EdgeS002G024082P04U ^ 2) + (q11EdgeS002G024082Y ^ 2)) = q11EdgeS002G024082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G024082P04AtanArgument_exact : q11EdgeS002G024082P04U / q11EdgeS002G024082Y = q11EdgeS002G024082P04AtanArgument := by
  have hBridge1 : q11EdgeS002G024082P04U = N3.frac (82529608296534265451) (50322585762570245000) := rfl
  have hBridge2 : q11EdgeS002G024082Y = N3.frac (1839386853000000) (10064517152514049) := rfl
  have hInt3 : (50322585762570245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (10064517152514049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9196934265000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1839386853000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (82529608296534265451 : Int) * 10064517152514049 * (9196934265000000000 : Int) = (82529608296534265451 : Int) * 50322585762570245000 * (1839386853000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G024082P04U / q11EdgeS002G024082Y) = N3.frac (82529608296534265451) (9196934265000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G024082P04AtanArgument = N3.frac (82529608296534265451) (9196934265000000000) := rfl
  have hInt10 : (9196934265000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (9196934265000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (82529608296534265451 : Int) * 9196934265000000000 = (82529608296534265451 : Int) * 9196934265000000000 := rfl
  have hBridge13 : (q11EdgeS002G024082P04U / q11EdgeS002G024082Y) = q11EdgeS002G024082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G024082P04LogK : Int := 2
def q11EdgeS002G024082P04LogDown : Rat := ((748503002561 : Rat) / 1099511627776)
def q11EdgeS002G024082P04LogUp : Rat := ((374251501281 : Rat) / 549755813888)
def q11EdgeS002G024082P04LogY : Rat := ((-351008625215 : Rat) / 1848014630337)
theorem q11EdgeS002G024082P04LogK_exact : logRed q11EdgeS002G024082P04LogArgument = q11EdgeS002G024082P04LogK := by
  have hBridge1 : q11EdgeS002G024082P04LogArgument = N3.frac (6895719845454108550635517002564132233401) (2532362637831237526480028559360025000000) := rfl
  have hInt2 : (2532362637831237526480028559360025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (22145153258850813747614922761939326601 : Int) * 6895719845454108550635517002564132233401 + (-60302095176408542655261141016959985444 : Int) * 2532362637831237526480028559360025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G024082P04LogArgument.num = (6895719845454108550635517002564132233401 : Int) ∧ q11EdgeS002G024082P04LogArgument.den = (2532362637831237526480028559360025000000 : Nat) := N3.canonical hInt2 (22145153258850813747614922761939326601) (-60302095176408542655261141016959985444) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 132 ≤ 6895719845454108550635517002564132233401 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (6895719845454108550635517002564132233401 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 6895719845454108550635517002564132233401 = 132 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 130 ≤ 2532362637831237526480028559360025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (2532362637831237526480028559360025000000 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 2532362637831237526480028559360025000000 = 130 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (2532362637831237526480028559360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (10129450551324950105920114237440100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6895719845454108550635517002564132233401 : Int) * 1 * (10129450551324950105920114237440100000000 : Int) = (6895719845454108550635517002564132233401 : Int) * 2532362637831237526480028559360025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G024082P04LogArgument / pow2z (2 : Int)) = N3.frac (6895719845454108550635517002564132233401) (10129450551324950105920114237440100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (10129450551324950105920114237440100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10129450551324950105920114237440099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (6895719845454108550635517002564132233401 : Int) * 3 ≤ (4 : Int) * 10129450551324950105920114237440100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19830642668937474771773905942068003299797 rfl
  have hBridge42 : (q11EdgeS002G024082P04LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (10129450551324950105920114237440100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10129450551324950105920114237440099999999 rfl
  have hInt45 : (2 : Int) * 10129450551324950105920114237440100000000 ≤ (6895719845454108550635517002564132233401 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 428258433712425440066322532812196700203 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G024082P04LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (132 : Int) - 130 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G024082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G024082P04LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 6895719845454108550635517002564132233401 : Int) - (Nat.log2 2532362637831237526480028559360025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G024082P04LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS002G024082P04LogDown_exact : rdn (q11EdgeS002G024082P04LogArgument / pow2z q11EdgeS002G024082P04LogK) = q11EdgeS002G024082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G024082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G024082P04LogK]
  have hBridge8 : pow2z q11EdgeS002G024082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082P04LogArgument = N3.frac (6895719845454108550635517002564132233401) (2532362637831237526480028559360025000000) := rfl
  have hInt10 : (2532362637831237526480028559360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (10129450551324950105920114237440100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6895719845454108550635517002564132233401 : Int) * 1 * (10129450551324950105920114237440100000000 : Int) = (6895719845454108550635517002564132233401 : Int) * 2532362637831237526480028559360025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G024082P04LogArgument / pow2z q11EdgeS002G024082P04LogK) = N3.frac (6895719845454108550635517002564132233401) (10129450551324950105920114237440100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (10129450551324950105920114237440100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (748503002561 : Int) * 10129450551324950105920114237440100000000 ≤ (6895719845454108550635517002564132233401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2612055341536930440573665395547766546176 rfl
  have hInt18 : (6895719845454108550635517002564132233401 : Int) * 1099511627776 < ((748503002561 : Int)+1) * 10129450551324950105920114237440100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7517395209788019665346448841892333453823 rfl
  have hBridge19 : (rdn (q11EdgeS002G024082P04LogArgument / pow2z q11EdgeS002G024082P04LogK)) = N3.frac (748503002561) 1099511627776 := root129_rdn_cert (748503002561 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G024082P04LogDown = N3.frac (748503002561) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (748503002561 : Int) * 1099511627776 = (748503002561 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G024082P04LogArgument / pow2z q11EdgeS002G024082P04LogK)) = q11EdgeS002G024082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G024082P04LogUp_exact : rup (q11EdgeS002G024082P04LogArgument / pow2z q11EdgeS002G024082P04LogK) = q11EdgeS002G024082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G024082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G024082P04LogK]
  have hBridge8 : pow2z q11EdgeS002G024082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082P04LogArgument = N3.frac (6895719845454108550635517002564132233401) (2532362637831237526480028559360025000000) := rfl
  have hInt10 : (2532362637831237526480028559360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (10129450551324950105920114237440100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6895719845454108550635517002564132233401 : Int) * 1 * (10129450551324950105920114237440100000000 : Int) = (6895719845454108550635517002564132233401 : Int) * 2532362637831237526480028559360025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G024082P04LogArgument / pow2z q11EdgeS002G024082P04LogK) = N3.frac (6895719845454108550635517002564132233401) (10129450551324950105920114237440100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (10129450551324950105920114237440100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((748503002562 : Int)-1) * 10129450551324950105920114237440100000000 < (6895719845454108550635517002564132233401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2612055341536930440573665395547766546175 rfl
  have hInt18 : (6895719845454108550635517002564132233401 : Int) * 1099511627776 ≤ (748503002562 : Int) * 10129450551324950105920114237440100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7517395209788019665346448841892333453824 rfl
  have hBridge19 : (rup (q11EdgeS002G024082P04LogArgument / pow2z q11EdgeS002G024082P04LogK)) = N3.frac (748503002562) 1099511627776 := root129_rup_cert (748503002562 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G024082P04LogUp = N3.frac (374251501281) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (748503002562 : Int) * 549755813888 = (374251501281 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G024082P04LogArgument / pow2z q11EdgeS002G024082P04LogK)) = q11EdgeS002G024082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G024082P04LogY_exact : logCoordinate q11EdgeS002G024082P04LogDown = q11EdgeS002G024082P04LogY := by
  have hBridge1 : q11EdgeS002G024082P04LogDown = N3.frac (748503002561) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((748503002561 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-351008625215 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G024082P04LogDown - (1 : Rat)) = N3.frac (-351008625215) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((748503002561 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1848014630337 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G024082P04LogDown + (1 : Rat)) = N3.frac (1848014630337) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1848014630337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1848014630337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-351008625215 : Int) * 1099511627776 * (1848014630337 : Int) = (-351008625215 : Int) * 1099511627776 * (1848014630337 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G024082P04LogDown - (1 : Rat)) / (q11EdgeS002G024082P04LogDown + (1 : Rat))) = N3.frac (-351008625215) (1848014630337) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G024082P04LogDown = ((q11EdgeS002G024082P04LogDown - (1 : Rat)) / (q11EdgeS002G024082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G024082P04LogDown = N3.frac (-351008625215) (1848014630337) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G024082P04LogY = N3.frac (-351008625215) (1848014630337) := rfl
  have hInt23 : (1848014630337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1848014630337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-351008625215 : Int) * 1848014630337 = (-351008625215 : Int) * 1848014630337 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G024082P04LogDown = q11EdgeS002G024082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G024082P04LogH0 : Rat := ((12070621530793267508670209542091178139490229932541267588836722674178844713114299800665384948166881568209812324165760576241716 : Rat) / 11924042673203624936192135008732866413795390003916518736649015896035140522883639467283307433109408240923699718515005008503791)
def q11EdgeS002G024082P04LogH1 : Rat := ((1189695327260270097826295894131405611311392025615917548324221481225852996982867457042325657486926533 : Rat) / 3491505346178162348220097407472478743748493426489163215280198952929703398677122234926432393087043439)
def q11EdgeS002G024082P04LogH2 : Rat := ((1049461488740581753384142618536552175441832041431212568040224959463840717856 : Rat) / 5111777069443951428336908841156845422547086981121506397561891096252332906155)
def q11EdgeS002G024082P04LogH3 : Rat := ((44000848583257215227451635915918677047119578567357 : Rat) / 299358153196533967846128613052646404582899755929199)
def q11EdgeS002G024082P04LogH4 : Rat := ((1432429715115315013786492 : Rat) / 12522246271111862122689753)
def q11EdgeS002G024082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G024082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G024082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G024082P04LogP1 : Rat := ((123207054975324333796225 : Rat) / 3415158073939598760733569)
def q11EdgeS002G024082P04LogP2 : Rat := ((15179978395692592674348593237350123719824250625 : Rat) / 11663304669994829916082932976077132646087003477761)
def q11EdgeS002G024082P04LogP3 : Rat := ((1870280432722332948848437863078294020895096072178077126870022078890625 : Rat) / 39832029112550270870157731229793600695172106346401348552430320230537659009)
def q11EdgeS002G024082P04LogP4 : Rat := ((230431744093693859691773516695797306755929110336944542541640462312119616600105537842812890625 : Rat) / 136032675825123208372211587304122548457733510122954410984942816347910522026381385776354508821573121)
def q11EdgeS002G024082P04LogP5 : Rat := ((28390816562611607724196931678384984538007563163490048354336690779123563472505879387879594480697242011523771962890625 : Rat) / 464573091163777594916576688651929860277742467685059171557753866079291189203258680543505484406860061334689599422662532798849)
def q11EdgeS002G024082P04LogP6 : Rat := ((3497948897024036983761945427158537132829570374462153221216745138185823299937130881072588121139474640975827049737713954444664911230712890625 : Rat) / 1586590543223052319183519442784564675984911823971219065138460033887206135299037329605707585362422901277944164231896308978273793933117981349958862081)
theorem q11EdgeS002G024082P04LogH6_exact : hsum (q11EdgeS002G024082P04LogY ^ 2) 6 0 = q11EdgeS002G024082P04LogH6 := by
  have hBridge1 : q11EdgeS002G024082P04LogY = N3.frac (-351008625215) (1848014630337) := rfl
  have hInt2 : (1848014630337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1848014630337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3415158073939598760733569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-351008625215 : Int) * (-351008625215 : Int) * (3415158073939598760733569 : Int) = (123207054975324333796225 : Int) * 1848014630337 * 1848014630337 := rfl
  have hBridge6 : (q11EdgeS002G024082P04LogY * q11EdgeS002G024082P04LogY) = N3.frac (123207054975324333796225) (3415158073939598760733569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P04LogY ^ 2) = (q11EdgeS002G024082P04LogY * q11EdgeS002G024082P04LogY) := pow_two q11EdgeS002G024082P04LogY
  have hBridge8 : (q11EdgeS002G024082P04LogY ^ 2) = N3.frac (123207054975324333796225) (3415158073939598760733569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G024082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G024082P04LogH5_exact : hsum (q11EdgeS002G024082P04LogY ^ 2) 5 1 = q11EdgeS002G024082P04LogH5 := by
  have hBridge1 : q11EdgeS002G024082P04LogY = N3.frac (-351008625215) (1848014630337) := rfl
  have hInt2 : (1848014630337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1848014630337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3415158073939598760733569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-351008625215 : Int) * (-351008625215 : Int) * (3415158073939598760733569 : Int) = (123207054975324333796225 : Int) * 1848014630337 * 1848014630337 := rfl
  have hBridge6 : (q11EdgeS002G024082P04LogY * q11EdgeS002G024082P04LogY) = N3.frac (123207054975324333796225) (3415158073939598760733569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P04LogY ^ 2) = (q11EdgeS002G024082P04LogY * q11EdgeS002G024082P04LogY) := pow_two q11EdgeS002G024082P04LogY
  have hBridge8 : (q11EdgeS002G024082P04LogY ^ 2) = N3.frac (123207054975324333796225) (3415158073939598760733569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G024082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3415158073939598760733569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (123207054975324333796225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3415158073939598760733569 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G024082P04LogY ^ 2) * q11EdgeS002G024082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G024082P04LogY ^ 2) * q11EdgeS002G024082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G024082P04LogY ^ 2) * q11EdgeS002G024082P04LogH6)) = q11EdgeS002G024082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G024082P04LogY ^ 2) 5 0 q11EdgeS002G024082P04LogH6 q11EdgeS002G024082P04LogH5 q11EdgeS002G024082P04LogH6_exact hBridge32
theorem q11EdgeS002G024082P04LogH4_exact : hsum (q11EdgeS002G024082P04LogY ^ 2) 4 2 = q11EdgeS002G024082P04LogH4 := by
  have hBridge1 : q11EdgeS002G024082P04LogY = N3.frac (-351008625215) (1848014630337) := rfl
  have hInt2 : (1848014630337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1848014630337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3415158073939598760733569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-351008625215 : Int) * (-351008625215 : Int) * (3415158073939598760733569 : Int) = (123207054975324333796225 : Int) * 1848014630337 * 1848014630337 := rfl
  have hBridge6 : (q11EdgeS002G024082P04LogY * q11EdgeS002G024082P04LogY) = N3.frac (123207054975324333796225) (3415158073939598760733569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P04LogY ^ 2) = (q11EdgeS002G024082P04LogY * q11EdgeS002G024082P04LogY) := pow_two q11EdgeS002G024082P04LogY
  have hBridge8 : (q11EdgeS002G024082P04LogY ^ 2) = N3.frac (123207054975324333796225) (3415158073939598760733569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082P04LogH4 = N3.frac (1432429715115315013786492) (12522246271111862122689753) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G024082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3415158073939598760733569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37566738813335586368069259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (123207054975324333796225 : Int) * (1 : Int) * (37566738813335586368069259 : Int) = (123207054975324333796225 : Int) * 3415158073939598760733569 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G024082P04LogY ^ 2) * q11EdgeS002G024082P04LogH5) = N3.frac (123207054975324333796225) (37566738813335586368069259) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37566738813335586368069259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12522246271111862122689753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37566738813335586368069259 + (123207054975324333796225 : Int) * 9) * (12522246271111862122689753 : Int) = (1432429715115315013786492 : Int) * 9 * 37566738813335586368069259 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G024082P04LogY ^ 2) * q11EdgeS002G024082P04LogH5)) = N3.frac (1432429715115315013786492) (12522246271111862122689753) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12522246271111862122689753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12522246271111862122689753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1432429715115315013786492 : Int) * 12522246271111862122689753 = (1432429715115315013786492 : Int) * 12522246271111862122689753 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G024082P04LogY ^ 2) * q11EdgeS002G024082P04LogH5)) = q11EdgeS002G024082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G024082P04LogY ^ 2) 4 1 q11EdgeS002G024082P04LogH5 q11EdgeS002G024082P04LogH4 q11EdgeS002G024082P04LogH5_exact hBridge32
theorem q11EdgeS002G024082P04LogH3_exact : hsum (q11EdgeS002G024082P04LogY ^ 2) 3 3 = q11EdgeS002G024082P04LogH3 := by
  have hBridge1 : q11EdgeS002G024082P04LogY = N3.frac (-351008625215) (1848014630337) := rfl
  have hInt2 : (1848014630337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1848014630337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3415158073939598760733569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-351008625215 : Int) * (-351008625215 : Int) * (3415158073939598760733569 : Int) = (123207054975324333796225 : Int) * 1848014630337 * 1848014630337 := rfl
  have hBridge6 : (q11EdgeS002G024082P04LogY * q11EdgeS002G024082P04LogY) = N3.frac (123207054975324333796225) (3415158073939598760733569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P04LogY ^ 2) = (q11EdgeS002G024082P04LogY * q11EdgeS002G024082P04LogY) := pow_two q11EdgeS002G024082P04LogY
  have hBridge8 : (q11EdgeS002G024082P04LogY ^ 2) = N3.frac (123207054975324333796225) (3415158073939598760733569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082P04LogH3 = N3.frac (44000848583257215227451635915918677047119578567357) (299358153196533967846128613052646404582899755929199) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G024082P04LogH4 = N3.frac (1432429715115315013786492) (12522246271111862122689753) := rfl
  have hInt19 : (3415158073939598760733569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12522246271111862122689753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (42765450456647709692304087578949486368985679418457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (123207054975324333796225 : Int) * (1432429715115315013786492 : Int) * (42765450456647709692304087578949486368985679418457 : Int) = (176485446658500790735364048138455811161985592700 : Int) * 3415158073939598760733569 * 12522246271111862122689753 := rfl
  have hBridge23 : ((q11EdgeS002G024082P04LogY ^ 2) * q11EdgeS002G024082P04LogH4) = N3.frac (176485446658500790735364048138455811161985592700) (42765450456647709692304087578949486368985679418457) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42765450456647709692304087578949486368985679418457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (299358153196533967846128613052646404582899755929199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 42765450456647709692304087578949486368985679418457 + (176485446658500790735364048138455811161985592700 : Int) * 7) * (299358153196533967846128613052646404582899755929199 : Int) = (44000848583257215227451635915918677047119578567357 : Int) * 7 * 42765450456647709692304087578949486368985679418457 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G024082P04LogY ^ 2) * q11EdgeS002G024082P04LogH4)) = N3.frac (44000848583257215227451635915918677047119578567357) (299358153196533967846128613052646404582899755929199) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (299358153196533967846128613052646404582899755929199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (299358153196533967846128613052646404582899755929199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (44000848583257215227451635915918677047119578567357 : Int) * 299358153196533967846128613052646404582899755929199 = (44000848583257215227451635915918677047119578567357 : Int) * 299358153196533967846128613052646404582899755929199 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G024082P04LogY ^ 2) * q11EdgeS002G024082P04LogH4)) = q11EdgeS002G024082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G024082P04LogY ^ 2) 3 2 q11EdgeS002G024082P04LogH4 q11EdgeS002G024082P04LogH3 q11EdgeS002G024082P04LogH4_exact hBridge32
theorem q11EdgeS002G024082P04LogH2_exact : hsum (q11EdgeS002G024082P04LogY ^ 2) 2 4 = q11EdgeS002G024082P04LogH2 := by
  have hBridge1 : q11EdgeS002G024082P04LogY = N3.frac (-351008625215) (1848014630337) := rfl
  have hInt2 : (1848014630337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1848014630337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3415158073939598760733569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-351008625215 : Int) * (-351008625215 : Int) * (3415158073939598760733569 : Int) = (123207054975324333796225 : Int) * 1848014630337 * 1848014630337 := rfl
  have hBridge6 : (q11EdgeS002G024082P04LogY * q11EdgeS002G024082P04LogY) = N3.frac (123207054975324333796225) (3415158073939598760733569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P04LogY ^ 2) = (q11EdgeS002G024082P04LogY * q11EdgeS002G024082P04LogY) := pow_two q11EdgeS002G024082P04LogY
  have hBridge8 : (q11EdgeS002G024082P04LogY ^ 2) = N3.frac (123207054975324333796225) (3415158073939598760733569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082P04LogH2 = N3.frac (1049461488740581753384142618536552175441832041431212568040224959463840717856) (5111777069443951428336908841156845422547086981121506397561891096252332906155) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G024082P04LogH3 = N3.frac (44000848583257215227451635915918677047119578567357) (299358153196533967846128613052646404582899755929199) := rfl
  have hInt19 : (3415158073939598760733569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (299358153196533967846128613052646404582899755929199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1022355413888790285667381768231369084509417396224301279512378219250466581231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (123207054975324333796225 : Int) * (44000848583257215227451635915918677047119578567357 : Int) * (1022355413888790285667381768231369084509417396224301279512378219250466581231 : Int) = (5421214970358293543352170061036618186482929041382257705569348042674827325 : Int) * 3415158073939598760733569 * 299358153196533967846128613052646404582899755929199 := rfl
  have hBridge23 : ((q11EdgeS002G024082P04LogY ^ 2) * q11EdgeS002G024082P04LogH3) = N3.frac (5421214970358293543352170061036618186482929041382257705569348042674827325) (1022355413888790285667381768231369084509417396224301279512378219250466581231) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1022355413888790285667381768231369084509417396224301279512378219250466581231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5111777069443951428336908841156845422547086981121506397561891096252332906155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1022355413888790285667381768231369084509417396224301279512378219250466581231 + (5421214970358293543352170061036618186482929041382257705569348042674827325 : Int) * 5) * (5111777069443951428336908841156845422547086981121506397561891096252332906155 : Int) = (1049461488740581753384142618536552175441832041431212568040224959463840717856 : Int) * 5 * 1022355413888790285667381768231369084509417396224301279512378219250466581231 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G024082P04LogY ^ 2) * q11EdgeS002G024082P04LogH3)) = N3.frac (1049461488740581753384142618536552175441832041431212568040224959463840717856) (5111777069443951428336908841156845422547086981121506397561891096252332906155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5111777069443951428336908841156845422547086981121506397561891096252332906155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5111777069443951428336908841156845422547086981121506397561891096252332906155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1049461488740581753384142618536552175441832041431212568040224959463840717856 : Int) * 5111777069443951428336908841156845422547086981121506397561891096252332906155 = (1049461488740581753384142618536552175441832041431212568040224959463840717856 : Int) * 5111777069443951428336908841156845422547086981121506397561891096252332906155 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G024082P04LogY ^ 2) * q11EdgeS002G024082P04LogH3)) = q11EdgeS002G024082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G024082P04LogY ^ 2) 2 3 q11EdgeS002G024082P04LogH3 q11EdgeS002G024082P04LogH2 q11EdgeS002G024082P04LogH3_exact hBridge32
theorem q11EdgeS002G024082P04LogH1_exact : hsum (q11EdgeS002G024082P04LogY ^ 2) 1 5 = q11EdgeS002G024082P04LogH1 := by
  have hBridge1 : q11EdgeS002G024082P04LogY = N3.frac (-351008625215) (1848014630337) := rfl
  have hInt2 : (1848014630337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1848014630337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3415158073939598760733569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-351008625215 : Int) * (-351008625215 : Int) * (3415158073939598760733569 : Int) = (123207054975324333796225 : Int) * 1848014630337 * 1848014630337 := rfl
  have hBridge6 : (q11EdgeS002G024082P04LogY * q11EdgeS002G024082P04LogY) = N3.frac (123207054975324333796225) (3415158073939598760733569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P04LogY ^ 2) = (q11EdgeS002G024082P04LogY * q11EdgeS002G024082P04LogY) := pow_two q11EdgeS002G024082P04LogY
  have hBridge8 : (q11EdgeS002G024082P04LogY ^ 2) = N3.frac (123207054975324333796225) (3415158073939598760733569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082P04LogH1 = N3.frac (1189695327260270097826295894131405611311392025615917548324221481225852996982867457042325657486926533) (3491505346178162348220097407472478743748493426489163215280198952929703398677122234926432393087043439) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G024082P04LogH2 = N3.frac (1049461488740581753384142618536552175441832041431212568040224959463840717856) (5111777069443951428336908841156845422547086981121506397561891096252332906155) := rfl
  have hInt19 : (3415158073939598760733569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5111777069443951428336908841156845422547086981121506397561891096252332906155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3491505346178162348220097407472478743748493426489163215280198952929703398677122234926432393087043439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (123207054975324333796225 : Int) * (1049461488740581753384142618536552175441832041431212568040224959463840717856 : Int) * (3491505346178162348220097407472478743748493426489163215280198952929703398677122234926432393087043439 : Int) = (25860211867549315086263424973912696728560883452863143230821830249285197423826712066848193124578720 : Int) * 3415158073939598760733569 * 5111777069443951428336908841156845422547086981121506397561891096252332906155 := rfl
  have hBridge23 : ((q11EdgeS002G024082P04LogY ^ 2) * q11EdgeS002G024082P04LogH2) = N3.frac (25860211867549315086263424973912696728560883452863143230821830249285197423826712066848193124578720) (3491505346178162348220097407472478743748493426489163215280198952929703398677122234926432393087043439) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3491505346178162348220097407472478743748493426489163215280198952929703398677122234926432393087043439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3491505346178162348220097407472478743748493426489163215280198952929703398677122234926432393087043439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3491505346178162348220097407472478743748493426489163215280198952929703398677122234926432393087043439 + (25860211867549315086263424973912696728560883452863143230821830249285197423826712066848193124578720 : Int) * 3) * (3491505346178162348220097407472478743748493426489163215280198952929703398677122234926432393087043439 : Int) = (1189695327260270097826295894131405611311392025615917548324221481225852996982867457042325657486926533 : Int) * 3 * 3491505346178162348220097407472478743748493426489163215280198952929703398677122234926432393087043439 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G024082P04LogY ^ 2) * q11EdgeS002G024082P04LogH2)) = N3.frac (1189695327260270097826295894131405611311392025615917548324221481225852996982867457042325657486926533) (3491505346178162348220097407472478743748493426489163215280198952929703398677122234926432393087043439) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3491505346178162348220097407472478743748493426489163215280198952929703398677122234926432393087043439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3491505346178162348220097407472478743748493426489163215280198952929703398677122234926432393087043439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1189695327260270097826295894131405611311392025615917548324221481225852996982867457042325657486926533 : Int) * 3491505346178162348220097407472478743748493426489163215280198952929703398677122234926432393087043439 = (1189695327260270097826295894131405611311392025615917548324221481225852996982867457042325657486926533 : Int) * 3491505346178162348220097407472478743748493426489163215280198952929703398677122234926432393087043439 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G024082P04LogY ^ 2) * q11EdgeS002G024082P04LogH2)) = q11EdgeS002G024082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G024082P04LogY ^ 2) 1 4 q11EdgeS002G024082P04LogH2 q11EdgeS002G024082P04LogH1 q11EdgeS002G024082P04LogH2_exact hBridge32
theorem q11EdgeS002G024082P04LogH0_exact : hsum (q11EdgeS002G024082P04LogY ^ 2) 0 6 = q11EdgeS002G024082P04LogH0 := by
  have hBridge1 : q11EdgeS002G024082P04LogY = N3.frac (-351008625215) (1848014630337) := rfl
  have hInt2 : (1848014630337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1848014630337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3415158073939598760733569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-351008625215 : Int) * (-351008625215 : Int) * (3415158073939598760733569 : Int) = (123207054975324333796225 : Int) * 1848014630337 * 1848014630337 := rfl
  have hBridge6 : (q11EdgeS002G024082P04LogY * q11EdgeS002G024082P04LogY) = N3.frac (123207054975324333796225) (3415158073939598760733569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P04LogY ^ 2) = (q11EdgeS002G024082P04LogY * q11EdgeS002G024082P04LogY) := pow_two q11EdgeS002G024082P04LogY
  have hBridge8 : (q11EdgeS002G024082P04LogY ^ 2) = N3.frac (123207054975324333796225) (3415158073939598760733569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082P04LogH0 = N3.frac (12070621530793267508670209542091178139490229932541267588836722674178844713114299800665384948166881568209812324165760576241716) (11924042673203624936192135008732866413795390003916518736649015896035140522883639467283307433109408240923699718515005008503791) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G024082P04LogH1 = N3.frac (1189695327260270097826295894131405611311392025615917548324221481225852996982867457042325657486926533) (3491505346178162348220097407472478743748493426489163215280198952929703398677122234926432393087043439) := rfl
  have hInt19 : (3415158073939598760733569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3491505346178162348220097407472478743748493426489163215280198952929703398677122234926432393087043439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11924042673203624936192135008732866413795390003916518736649015896035140522883639467283307433109408240923699718515005008503791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (123207054975324333796225 : Int) * (1189695327260270097826295894131405611311392025615917548324221481225852996982867457042325657486926533 : Int) * (11924042673203624936192135008732866413795390003916518736649015896035140522883639467283307433109408240923699718515005008503791 : Int) = (146578857589642572478074533358311725694839928624748852187706778143704190230660333382077515057473327286112605650755567737925 : Int) * 3415158073939598760733569 * 3491505346178162348220097407472478743748493426489163215280198952929703398677122234926432393087043439 := rfl
  have hBridge23 : ((q11EdgeS002G024082P04LogY ^ 2) * q11EdgeS002G024082P04LogH1) = N3.frac (146578857589642572478074533358311725694839928624748852187706778143704190230660333382077515057473327286112605650755567737925) (11924042673203624936192135008732866413795390003916518736649015896035140522883639467283307433109408240923699718515005008503791) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11924042673203624936192135008732866413795390003916518736649015896035140522883639467283307433109408240923699718515005008503791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11924042673203624936192135008732866413795390003916518736649015896035140522883639467283307433109408240923699718515005008503791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11924042673203624936192135008732866413795390003916518736649015896035140522883639467283307433109408240923699718515005008503791 + (146578857589642572478074533358311725694839928624748852187706778143704190230660333382077515057473327286112605650755567737925 : Int) * 1) * (11924042673203624936192135008732866413795390003916518736649015896035140522883639467283307433109408240923699718515005008503791 : Int) = (12070621530793267508670209542091178139490229932541267588836722674178844713114299800665384948166881568209812324165760576241716 : Int) * 1 * 11924042673203624936192135008732866413795390003916518736649015896035140522883639467283307433109408240923699718515005008503791 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G024082P04LogY ^ 2) * q11EdgeS002G024082P04LogH1)) = N3.frac (12070621530793267508670209542091178139490229932541267588836722674178844713114299800665384948166881568209812324165760576241716) (11924042673203624936192135008732866413795390003916518736649015896035140522883639467283307433109408240923699718515005008503791) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11924042673203624936192135008732866413795390003916518736649015896035140522883639467283307433109408240923699718515005008503791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11924042673203624936192135008732866413795390003916518736649015896035140522883639467283307433109408240923699718515005008503791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12070621530793267508670209542091178139490229932541267588836722674178844713114299800665384948166881568209812324165760576241716 : Int) * 11924042673203624936192135008732866413795390003916518736649015896035140522883639467283307433109408240923699718515005008503791 = (12070621530793267508670209542091178139490229932541267588836722674178844713114299800665384948166881568209812324165760576241716 : Int) * 11924042673203624936192135008732866413795390003916518736649015896035140522883639467283307433109408240923699718515005008503791 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G024082P04LogY ^ 2) * q11EdgeS002G024082P04LogH1)) = q11EdgeS002G024082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G024082P04LogY ^ 2) 0 5 q11EdgeS002G024082P04LogH1 q11EdgeS002G024082P04LogH0 q11EdgeS002G024082P04LogH1_exact hBridge32
theorem q11EdgeS002G024082P04LogP0_exact : (q11EdgeS002G024082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G024082P04LogP0 := by
  have hBridge1 : q11EdgeS002G024082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G024082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G024082P04LogP1_exact : (q11EdgeS002G024082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G024082P04LogP1 := by
  have hBridge1 : q11EdgeS002G024082P04LogP1 = N3.frac (123207054975324333796225) (3415158073939598760733569) := rfl
  have hBridge2 : q11EdgeS002G024082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G024082P04LogY = N3.frac (-351008625215) (1848014630337) := rfl
  have hInt4 : (1848014630337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1848014630337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3415158073939598760733569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-351008625215 : Int) * (-351008625215 : Int) * (3415158073939598760733569 : Int) = (123207054975324333796225 : Int) * 1848014630337 * 1848014630337 := rfl
  have hBridge8 : (q11EdgeS002G024082P04LogY * q11EdgeS002G024082P04LogY) = N3.frac (123207054975324333796225) (3415158073939598760733569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082P04LogY ^ 2) = (q11EdgeS002G024082P04LogY * q11EdgeS002G024082P04LogY) := pow_two q11EdgeS002G024082P04LogY
  have hBridge10 : (q11EdgeS002G024082P04LogY ^ 2) = N3.frac (123207054975324333796225) (3415158073939598760733569) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3415158073939598760733569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3415158073939598760733569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (123207054975324333796225 : Int) * (3415158073939598760733569 : Int) = (123207054975324333796225 : Int) * 1 * 3415158073939598760733569 := rfl
  have hBridge15 : (q11EdgeS002G024082P04LogP0 * (q11EdgeS002G024082P04LogY ^ 2)) = N3.frac (123207054975324333796225) (3415158073939598760733569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3415158073939598760733569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3415158073939598760733569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (123207054975324333796225 : Int) * 3415158073939598760733569 = (123207054975324333796225 : Int) * 3415158073939598760733569 := rfl
  have hBridge19 : (q11EdgeS002G024082P04LogP0 * (q11EdgeS002G024082P04LogY ^ 2)) = q11EdgeS002G024082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082P04LogY ^ 2) 0 q11EdgeS002G024082P04LogP0 q11EdgeS002G024082P04LogP1 q11EdgeS002G024082P04LogP0_exact hBridge19
theorem q11EdgeS002G024082P04LogP2_exact : (q11EdgeS002G024082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G024082P04LogP2 := by
  have hBridge1 : q11EdgeS002G024082P04LogP2 = N3.frac (15179978395692592674348593237350123719824250625) (11663304669994829916082932976077132646087003477761) := rfl
  have hBridge2 : q11EdgeS002G024082P04LogP1 = N3.frac (123207054975324333796225) (3415158073939598760733569) := rfl
  have hBridge3 : q11EdgeS002G024082P04LogY = N3.frac (-351008625215) (1848014630337) := rfl
  have hInt4 : (1848014630337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1848014630337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3415158073939598760733569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-351008625215 : Int) * (-351008625215 : Int) * (3415158073939598760733569 : Int) = (123207054975324333796225 : Int) * 1848014630337 * 1848014630337 := rfl
  have hBridge8 : (q11EdgeS002G024082P04LogY * q11EdgeS002G024082P04LogY) = N3.frac (123207054975324333796225) (3415158073939598760733569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082P04LogY ^ 2) = (q11EdgeS002G024082P04LogY * q11EdgeS002G024082P04LogY) := pow_two q11EdgeS002G024082P04LogY
  have hBridge10 : (q11EdgeS002G024082P04LogY ^ 2) = N3.frac (123207054975324333796225) (3415158073939598760733569) := hBridge9.trans hBridge8
  have hInt11 : (3415158073939598760733569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3415158073939598760733569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11663304669994829916082932976077132646087003477761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (123207054975324333796225 : Int) * (123207054975324333796225 : Int) * (11663304669994829916082932976077132646087003477761 : Int) = (15179978395692592674348593237350123719824250625 : Int) * 3415158073939598760733569 * 3415158073939598760733569 := rfl
  have hBridge15 : (q11EdgeS002G024082P04LogP1 * (q11EdgeS002G024082P04LogY ^ 2)) = N3.frac (15179978395692592674348593237350123719824250625) (11663304669994829916082932976077132646087003477761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11663304669994829916082932976077132646087003477761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11663304669994829916082932976077132646087003477761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15179978395692592674348593237350123719824250625 : Int) * 11663304669994829916082932976077132646087003477761 = (15179978395692592674348593237350123719824250625 : Int) * 11663304669994829916082932976077132646087003477761 := rfl
  have hBridge19 : (q11EdgeS002G024082P04LogP1 * (q11EdgeS002G024082P04LogY ^ 2)) = q11EdgeS002G024082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082P04LogY ^ 2) 1 q11EdgeS002G024082P04LogP1 q11EdgeS002G024082P04LogP2 q11EdgeS002G024082P04LogP1_exact hBridge19
theorem q11EdgeS002G024082P04LogP3_exact : (q11EdgeS002G024082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G024082P04LogP3 := by
  have hBridge1 : q11EdgeS002G024082P04LogP3 = N3.frac (1870280432722332948848437863078294020895096072178077126870022078890625) (39832029112550270870157731229793600695172106346401348552430320230537659009) := rfl
  have hBridge2 : q11EdgeS002G024082P04LogP2 = N3.frac (15179978395692592674348593237350123719824250625) (11663304669994829916082932976077132646087003477761) := rfl
  have hBridge3 : q11EdgeS002G024082P04LogY = N3.frac (-351008625215) (1848014630337) := rfl
  have hInt4 : (1848014630337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1848014630337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3415158073939598760733569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-351008625215 : Int) * (-351008625215 : Int) * (3415158073939598760733569 : Int) = (123207054975324333796225 : Int) * 1848014630337 * 1848014630337 := rfl
  have hBridge8 : (q11EdgeS002G024082P04LogY * q11EdgeS002G024082P04LogY) = N3.frac (123207054975324333796225) (3415158073939598760733569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082P04LogY ^ 2) = (q11EdgeS002G024082P04LogY * q11EdgeS002G024082P04LogY) := pow_two q11EdgeS002G024082P04LogY
  have hBridge10 : (q11EdgeS002G024082P04LogY ^ 2) = N3.frac (123207054975324333796225) (3415158073939598760733569) := hBridge9.trans hBridge8
  have hInt11 : (11663304669994829916082932976077132646087003477761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3415158073939598760733569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (39832029112550270870157731229793600695172106346401348552430320230537659009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15179978395692592674348593237350123719824250625 : Int) * (123207054975324333796225 : Int) * (39832029112550270870157731229793600695172106346401348552430320230537659009 : Int) = (1870280432722332948848437863078294020895096072178077126870022078890625 : Int) * 11663304669994829916082932976077132646087003477761 * 3415158073939598760733569 := rfl
  have hBridge15 : (q11EdgeS002G024082P04LogP2 * (q11EdgeS002G024082P04LogY ^ 2)) = N3.frac (1870280432722332948848437863078294020895096072178077126870022078890625) (39832029112550270870157731229793600695172106346401348552430320230537659009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (39832029112550270870157731229793600695172106346401348552430320230537659009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (39832029112550270870157731229793600695172106346401348552430320230537659009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1870280432722332948848437863078294020895096072178077126870022078890625 : Int) * 39832029112550270870157731229793600695172106346401348552430320230537659009 = (1870280432722332948848437863078294020895096072178077126870022078890625 : Int) * 39832029112550270870157731229793600695172106346401348552430320230537659009 := rfl
  have hBridge19 : (q11EdgeS002G024082P04LogP2 * (q11EdgeS002G024082P04LogY ^ 2)) = q11EdgeS002G024082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082P04LogY ^ 2) 2 q11EdgeS002G024082P04LogP2 q11EdgeS002G024082P04LogP3 q11EdgeS002G024082P04LogP2_exact hBridge19
theorem q11EdgeS002G024082P04LogP4_exact : (q11EdgeS002G024082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G024082P04LogP4 := by
  have hBridge1 : q11EdgeS002G024082P04LogP4 = N3.frac (230431744093693859691773516695797306755929110336944542541640462312119616600105537842812890625) (136032675825123208372211587304122548457733510122954410984942816347910522026381385776354508821573121) := rfl
  have hBridge2 : q11EdgeS002G024082P04LogP3 = N3.frac (1870280432722332948848437863078294020895096072178077126870022078890625) (39832029112550270870157731229793600695172106346401348552430320230537659009) := rfl
  have hBridge3 : q11EdgeS002G024082P04LogY = N3.frac (-351008625215) (1848014630337) := rfl
  have hInt4 : (1848014630337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1848014630337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3415158073939598760733569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-351008625215 : Int) * (-351008625215 : Int) * (3415158073939598760733569 : Int) = (123207054975324333796225 : Int) * 1848014630337 * 1848014630337 := rfl
  have hBridge8 : (q11EdgeS002G024082P04LogY * q11EdgeS002G024082P04LogY) = N3.frac (123207054975324333796225) (3415158073939598760733569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082P04LogY ^ 2) = (q11EdgeS002G024082P04LogY * q11EdgeS002G024082P04LogY) := pow_two q11EdgeS002G024082P04LogY
  have hBridge10 : (q11EdgeS002G024082P04LogY ^ 2) = N3.frac (123207054975324333796225) (3415158073939598760733569) := hBridge9.trans hBridge8
  have hInt11 : (39832029112550270870157731229793600695172106346401348552430320230537659009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3415158073939598760733569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (136032675825123208372211587304122548457733510122954410984942816347910522026381385776354508821573121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1870280432722332948848437863078294020895096072178077126870022078890625 : Int) * (123207054975324333796225 : Int) * (136032675825123208372211587304122548457733510122954410984942816347910522026381385776354508821573121 : Int) = (230431744093693859691773516695797306755929110336944542541640462312119616600105537842812890625 : Int) * 39832029112550270870157731229793600695172106346401348552430320230537659009 * 3415158073939598760733569 := rfl
  have hBridge15 : (q11EdgeS002G024082P04LogP3 * (q11EdgeS002G024082P04LogY ^ 2)) = N3.frac (230431744093693859691773516695797306755929110336944542541640462312119616600105537842812890625) (136032675825123208372211587304122548457733510122954410984942816347910522026381385776354508821573121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (136032675825123208372211587304122548457733510122954410984942816347910522026381385776354508821573121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (136032675825123208372211587304122548457733510122954410984942816347910522026381385776354508821573121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (230431744093693859691773516695797306755929110336944542541640462312119616600105537842812890625 : Int) * 136032675825123208372211587304122548457733510122954410984942816347910522026381385776354508821573121 = (230431744093693859691773516695797306755929110336944542541640462312119616600105537842812890625 : Int) * 136032675825123208372211587304122548457733510122954410984942816347910522026381385776354508821573121 := rfl
  have hBridge19 : (q11EdgeS002G024082P04LogP3 * (q11EdgeS002G024082P04LogY ^ 2)) = q11EdgeS002G024082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082P04LogY ^ 2) 3 q11EdgeS002G024082P04LogP3 q11EdgeS002G024082P04LogP4 q11EdgeS002G024082P04LogP3_exact hBridge19
theorem q11EdgeS002G024082P04LogP5_exact : (q11EdgeS002G024082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G024082P04LogP5 := by
  have hBridge1 : q11EdgeS002G024082P04LogP5 = N3.frac (28390816562611607724196931678384984538007563163490048354336690779123563472505879387879594480697242011523771962890625) (464573091163777594916576688651929860277742467685059171557753866079291189203258680543505484406860061334689599422662532798849) := rfl
  have hBridge2 : q11EdgeS002G024082P04LogP4 = N3.frac (230431744093693859691773516695797306755929110336944542541640462312119616600105537842812890625) (136032675825123208372211587304122548457733510122954410984942816347910522026381385776354508821573121) := rfl
  have hBridge3 : q11EdgeS002G024082P04LogY = N3.frac (-351008625215) (1848014630337) := rfl
  have hInt4 : (1848014630337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1848014630337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3415158073939598760733569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-351008625215 : Int) * (-351008625215 : Int) * (3415158073939598760733569 : Int) = (123207054975324333796225 : Int) * 1848014630337 * 1848014630337 := rfl
  have hBridge8 : (q11EdgeS002G024082P04LogY * q11EdgeS002G024082P04LogY) = N3.frac (123207054975324333796225) (3415158073939598760733569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082P04LogY ^ 2) = (q11EdgeS002G024082P04LogY * q11EdgeS002G024082P04LogY) := pow_two q11EdgeS002G024082P04LogY
  have hBridge10 : (q11EdgeS002G024082P04LogY ^ 2) = N3.frac (123207054975324333796225) (3415158073939598760733569) := hBridge9.trans hBridge8
  have hInt11 : (136032675825123208372211587304122548457733510122954410984942816347910522026381385776354508821573121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3415158073939598760733569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (464573091163777594916576688651929860277742467685059171557753866079291189203258680543505484406860061334689599422662532798849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (230431744093693859691773516695797306755929110336944542541640462312119616600105537842812890625 : Int) * (123207054975324333796225 : Int) * (464573091163777594916576688651929860277742467685059171557753866079291189203258680543505484406860061334689599422662532798849 : Int) = (28390816562611607724196931678384984538007563163490048354336690779123563472505879387879594480697242011523771962890625 : Int) * 136032675825123208372211587304122548457733510122954410984942816347910522026381385776354508821573121 * 3415158073939598760733569 := rfl
  have hBridge15 : (q11EdgeS002G024082P04LogP4 * (q11EdgeS002G024082P04LogY ^ 2)) = N3.frac (28390816562611607724196931678384984538007563163490048354336690779123563472505879387879594480697242011523771962890625) (464573091163777594916576688651929860277742467685059171557753866079291189203258680543505484406860061334689599422662532798849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (464573091163777594916576688651929860277742467685059171557753866079291189203258680543505484406860061334689599422662532798849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (464573091163777594916576688651929860277742467685059171557753866079291189203258680543505484406860061334689599422662532798849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (28390816562611607724196931678384984538007563163490048354336690779123563472505879387879594480697242011523771962890625 : Int) * 464573091163777594916576688651929860277742467685059171557753866079291189203258680543505484406860061334689599422662532798849 = (28390816562611607724196931678384984538007563163490048354336690779123563472505879387879594480697242011523771962890625 : Int) * 464573091163777594916576688651929860277742467685059171557753866079291189203258680543505484406860061334689599422662532798849 := rfl
  have hBridge19 : (q11EdgeS002G024082P04LogP4 * (q11EdgeS002G024082P04LogY ^ 2)) = q11EdgeS002G024082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082P04LogY ^ 2) 4 q11EdgeS002G024082P04LogP4 q11EdgeS002G024082P04LogP5 q11EdgeS002G024082P04LogP4_exact hBridge19
theorem q11EdgeS002G024082P04LogP6_exact : (q11EdgeS002G024082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G024082P04LogP6 := by
  have hBridge1 : q11EdgeS002G024082P04LogP6 = N3.frac (3497948897024036983761945427158537132829570374462153221216745138185823299937130881072588121139474640975827049737713954444664911230712890625) (1586590543223052319183519442784564675984911823971219065138460033887206135299037329605707585362422901277944164231896308978273793933117981349958862081) := rfl
  have hBridge2 : q11EdgeS002G024082P04LogP5 = N3.frac (28390816562611607724196931678384984538007563163490048354336690779123563472505879387879594480697242011523771962890625) (464573091163777594916576688651929860277742467685059171557753866079291189203258680543505484406860061334689599422662532798849) := rfl
  have hBridge3 : q11EdgeS002G024082P04LogY = N3.frac (-351008625215) (1848014630337) := rfl
  have hInt4 : (1848014630337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1848014630337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3415158073939598760733569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-351008625215 : Int) * (-351008625215 : Int) * (3415158073939598760733569 : Int) = (123207054975324333796225 : Int) * 1848014630337 * 1848014630337 := rfl
  have hBridge8 : (q11EdgeS002G024082P04LogY * q11EdgeS002G024082P04LogY) = N3.frac (123207054975324333796225) (3415158073939598760733569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082P04LogY ^ 2) = (q11EdgeS002G024082P04LogY * q11EdgeS002G024082P04LogY) := pow_two q11EdgeS002G024082P04LogY
  have hBridge10 : (q11EdgeS002G024082P04LogY ^ 2) = N3.frac (123207054975324333796225) (3415158073939598760733569) := hBridge9.trans hBridge8
  have hInt11 : (464573091163777594916576688651929860277742467685059171557753866079291189203258680543505484406860061334689599422662532798849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3415158073939598760733569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1586590543223052319183519442784564675984911823971219065138460033887206135299037329605707585362422901277944164231896308978273793933117981349958862081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (28390816562611607724196931678384984538007563163490048354336690779123563472505879387879594480697242011523771962890625 : Int) * (123207054975324333796225 : Int) * (1586590543223052319183519442784564675984911823971219065138460033887206135299037329605707585362422901277944164231896308978273793933117981349958862081 : Int) = (3497948897024036983761945427158537132829570374462153221216745138185823299937130881072588121139474640975827049737713954444664911230712890625 : Int) * 464573091163777594916576688651929860277742467685059171557753866079291189203258680543505484406860061334689599422662532798849 * 3415158073939598760733569 := rfl
  have hBridge15 : (q11EdgeS002G024082P04LogP5 * (q11EdgeS002G024082P04LogY ^ 2)) = N3.frac (3497948897024036983761945427158537132829570374462153221216745138185823299937130881072588121139474640975827049737713954444664911230712890625) (1586590543223052319183519442784564675984911823971219065138460033887206135299037329605707585362422901277944164231896308978273793933117981349958862081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1586590543223052319183519442784564675984911823971219065138460033887206135299037329605707585362422901277944164231896308978273793933117981349958862081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1586590543223052319183519442784564675984911823971219065138460033887206135299037329605707585362422901277944164231896308978273793933117981349958862081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3497948897024036983761945427158537132829570374462153221216745138185823299937130881072588121139474640975827049737713954444664911230712890625 : Int) * 1586590543223052319183519442784564675984911823971219065138460033887206135299037329605707585362422901277944164231896308978273793933117981349958862081 = (3497948897024036983761945427158537132829570374462153221216745138185823299937130881072588121139474640975827049737713954444664911230712890625 : Int) * 1586590543223052319183519442784564675984911823971219065138460033887206135299037329605707585362422901277944164231896308978273793933117981349958862081 := rfl
  have hBridge19 : (q11EdgeS002G024082P04LogP5 * (q11EdgeS002G024082P04LogY ^ 2)) = q11EdgeS002G024082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082P04LogY ^ 2) 5 q11EdgeS002G024082P04LogP5 q11EdgeS002G024082P04LogP6 q11EdgeS002G024082P04LogP5_exact hBridge19
def q11EdgeS002G024082P04LogPositive : QI := ⟨((1101433783179 : Rat) / 1099511627776), ((275358446273 : Rat) / 274877906944)⟩
theorem q11EdgeS002G024082P04LogPositive_exact : logPos q11EdgeS002G024082P04LogArgument q11EdgeS002G024082P04LogK = q11EdgeS002G024082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G024082P04LogArgument q11EdgeS002G024082P04LogK q11EdgeS002G024082P04LogDown q11EdgeS002G024082P04LogUp q11EdgeS002G024082P04LogY q11EdgeS002G024082P04LogH0 q11EdgeS002G024082P04LogP6 q11EdgeS002G024082P04LogPositive
    q11EdgeS002G024082P04LogDown_exact q11EdgeS002G024082P04LogUp_exact q11EdgeS002G024082P04LogY_exact q11EdgeS002G024082P04LogH0_exact q11EdgeS002G024082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G024082P04LogDown = N3.frac (748503002561) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G024082P04LogUp = N3.frac (374251501281) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G024082P04LogY = N3.frac (-351008625215) (1848014630337) := rfl
  have hBridge7 : q11EdgeS002G024082P04LogH0 = N3.frac (12070621530793267508670209542091178139490229932541267588836722674178844713114299800665384948166881568209812324165760576241716) (11924042673203624936192135008732866413795390003916518736649015896035140522883639467283307433109408240923699718515005008503791) := rfl
  have hBridge8 : q11EdgeS002G024082P04LogP6 = N3.frac (3497948897024036983761945427158537132829570374462153221216745138185823299937130881072588121139474640975827049737713954444664911230712890625) (1586590543223052319183519442784564675984911823971219065138460033887206135299037329605707585362422901277944164231896308978273793933117981349958862081) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (748503002561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 748503002560 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G024082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1848014630337 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1848014630336 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-351008625215 : Int) * 1 < (0 : Int) * 1848014630337 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 351008625214 rfl
  have hBridge16 : q11EdgeS002G024082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G024082P04LogY) = N3.frac (351008625215) (1848014630337) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-351008625215) (1848014630337))
  have hInt18 : (1848014630337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (11924042673203624936192135008732866413795390003916518736649015896035140522883639467283307433109408240923699718515005008503791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22035805312843010231985503590570264392472490535242530355316365365226217037358657879396744991648407424827432370733897935377836866328107567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-351008625215 : Int) * (12070621530793267508670209542091178139490229932541267588836722674178844713114299800665384948166881568209812324165760576241716 : Int) * (22035805312843010231985503590570264392472490535242530355316365365226217037358657879396744991648407424827432370733897935377836866328107567 : Int) = (-4236892269014323616596058344195399114922127109545552527611015906969734661787221454188905312894811133651049472578587541641450924692468940 : Int) * 1848014630337 * 11924042673203624936192135008732866413795390003916518736649015896035140522883639467283307433109408240923699718515005008503791 := rfl
  have hBridge22 : (q11EdgeS002G024082P04LogY * q11EdgeS002G024082P04LogH0) = N3.frac (-4236892269014323616596058344195399114922127109545552527611015906969734661787221454188905312894811133651049472578587541641450924692468940) (22035805312843010231985503590570264392472490535242530355316365365226217037358657879396744991648407424827432370733897935377836866328107567) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (22035805312843010231985503590570264392472490535242530355316365365226217037358657879396744991648407424827432370733897935377836866328107567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (22035805312843010231985503590570264392472490535242530355316365365226217037358657879396744991648407424827432370733897935377836866328107567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-4236892269014323616596058344195399114922127109545552527611015906969734661787221454188905312894811133651049472578587541641450924692468940 : Int) * (22035805312843010231985503590570264392472490535242530355316365365226217037358657879396744991648407424827432370733897935377836866328107567 : Int) = (-8473784538028647233192116688390798229844254219091105055222031813939469323574442908377810625789622267302098945157175083282901849384937880 : Int) * 1 * 22035805312843010231985503590570264392472490535242530355316365365226217037358657879396744991648407424827432370733897935377836866328107567 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G024082P04LogY * q11EdgeS002G024082P04LogH0)) = N3.frac (-8473784538028647233192116688390798229844254219091105055222031813939469323574442908377810625789622267302098945157175083282901849384937880) (22035805312843010231985503590570264392472490535242530355316365365226217037358657879396744991648407424827432370733897935377836866328107567) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1848014630337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1586590543223052319183519442784564675984911823971219065138460033887206135299037329605707585362422901277944164231896308978273793933117981349958862081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2932042536230529052172742216720169511619725005765712815989097943245513739278368877623255329328854830075823029554334274980999379459685539606251886738776381551297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (351008625215 : Int) * (3497948897024036983761945427158537132829570374462153221216745138185823299937130881072588121139474640975827049737713954444664911230712890625 : Int) * (2932042536230529052172742216720169511619725005765712815989097943245513739278368877623255329328854830075823029554334274980999379459685539606251886738776381551297 : Int) = (1227810233416732826479595743220774042845035340039053147227973480491641035713846906496810821023106872996280758776044401486542969282442545422659912109375 : Int) * 1848014630337 * 1586590543223052319183519442784564675984911823971219065138460033887206135299037329605707585362422901277944164231896308978273793933117981349958862081 := rfl
  have hBridge32 : ((-q11EdgeS002G024082P04LogY) * q11EdgeS002G024082P04LogP6) = N3.frac (1227810233416732826479595743220774042845035340039053147227973480491641035713846906496810821023106872996280758776044401486542969282442545422659912109375) (2932042536230529052172742216720169511619725005765712815989097943245513739278368877623255329328854830075823029554334274980999379459685539606251886738776381551297) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1848014630337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1848014630337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3415158073939598760733569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-351008625215 : Int) * (-351008625215 : Int) * (3415158073939598760733569 : Int) = (123207054975324333796225 : Int) * 1848014630337 * 1848014630337 := rfl
  have hBridge37 : (q11EdgeS002G024082P04LogY * q11EdgeS002G024082P04LogY) = N3.frac (123207054975324333796225) (3415158073939598760733569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G024082P04LogY ^ 2) = (q11EdgeS002G024082P04LogY * q11EdgeS002G024082P04LogY) := pow_two q11EdgeS002G024082P04LogY
  have hBridge39 : (q11EdgeS002G024082P04LogY ^ 2) = N3.frac (123207054975324333796225) (3415158073939598760733569) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3415158073939598760733569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3415158073939598760733569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3415158073939598760733569 - (123207054975324333796225 : Int) * 1) * (3415158073939598760733569 : Int) = (3291951018964274426937344 : Int) * 1 * 3415158073939598760733569 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G024082P04LogY ^ 2)) = N3.frac (3291951018964274426937344) (3415158073939598760733569) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2932042536230529052172742216720169511619725005765712815989097943245513739278368877623255329328854830075823029554334274980999379459685539606251886738776381551297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3415158073939598760733569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2826264613765399462890142937179554699948205221109330757861250723644533465354099940569358940256946635115642722130061195702695909814505994452134973148050722127872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3291951018964274426937344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1227810233416732826479595743220774042845035340039053147227973480491641035713846906496810821023106872996280758776044401486542969282442545422659912109375 : Int) * 3415158073939598760733569 * (2826264613765399462890142937179554699948205221109330757861250723644533465354099940569358940256946635115642722130061195702695909814505994452134973148050722127872 : Int) = (1227810233416732826479595743220774042845035340039053147227973480491641035713846906496810821023106872996280758776044401486542969282442545422659912109375 : Int) * 2932042536230529052172742216720169511619725005765712815989097943245513739278368877623255329328854830075823029554334274980999379459685539606251886738776381551297 * (3291951018964274426937344 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G024082P04LogY) * q11EdgeS002G024082P04LogP6) / ((1 : Rat) - (q11EdgeS002G024082P04LogY ^ 2))) = N3.frac (1227810233416732826479595743220774042845035340039053147227973480491641035713846906496810821023106872996280758776044401486542969282442545422659912109375) (2826264613765399462890142937179554699948205221109330757861250723644533465354099940569358940256946635115642722130061195702695909814505994452134973148050722127872) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2826264613765399462890142937179554699948205221109330757861250723644533465354099940569358940256946635115642722130061195702695909814505994452134973148050722127872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1413132306882699731445071468589777349974102610554665378930625361822266732677049970284679470128473317557821361065030597851347954907252997226067486574025361063936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1227810233416732826479595743220774042845035340039053147227973480491641035713846906496810821023106872996280758776044401486542969282442545422659912109375 : Int) * (1413132306882699731445071468589777349974102610554665378930625361822266732677049970284679470128473317557821361065030597851347954907252997226067486574025361063936 : Int) = (1227810233416732826479595743220774042845035340039053147227973480491641035713846906496810821023106872996280758776044401486542969282442545422659912109375 : Int) * 1 * 2826264613765399462890142937179554699948205221109330757861250723644533465354099940569358940256946635115642722130061195702695909814505994452134973148050722127872 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G024082P04LogY) * q11EdgeS002G024082P04LogP6) / ((1 : Rat) - (q11EdgeS002G024082P04LogY ^ 2)))) = N3.frac (1227810233416732826479595743220774042845035340039053147227973480491641035713846906496810821023106872996280758776044401486542969282442545422659912109375) (1413132306882699731445071468589777349974102610554665378930625361822266732677049970284679470128473317557821361065030597851347954907252997226067486574025361063936) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS002G024082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G024082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G024082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G024082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((374251501281 : Int) * 1099511627776 - (748503002561 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G024082P04LogUp - q11EdgeS002G024082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (748503002561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (748503002561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (748503002561 : Int) = (1 : Int) * 1099511627776 * (748503002561 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G024082P04LogUp - q11EdgeS002G024082P04LogDown) / q11EdgeS002G024082P04LogDown) = N3.frac (1) (748503002561) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (22035805312843010231985503590570264392472490535242530355316365365226217037358657879396744991648407424827432370733897935377836866328107567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1413132306882699731445071468589777349974102610554665378930625361822266732677049970284679470128473317557821361065030597851347954907252997226067486574025361063936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (108811187629967879321270503081412855948005901012709234177658152860314538416132847711920319199892445451952244802007356034553792527858480786407196466199952801923072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-8473784538028647233192116688390798229844254219091105055222031813939469323574442908377810625789622267302098945157175083282901849384937880 : Int) * 1413132306882699731445071468589777349974102610554665378930625361822266732677049970284679470128473317557821361065030597851347954907252997226067486574025361063936 - (1227810233416732826479595743220774042845035340039053147227973480491641035713846906496810821023106872996280758776044401486542969282442545422659912109375 : Int) * 22035805312843010231985503590570264392472490535242530355316365365226217037358657879396744991648407424827432370733897935377836866328107567) * (108811187629967879321270503081412855948005901012709234177658152860314538416132847711920319199892445451952244802007356034553792527858480786407196466199952801923072 : Int) = (-41842925561212066025890085636348298919210621163941161688632692398798075653270739000501481633596999152545867322453498039069482877374346273189310425133611370707955 : Int) * 22035805312843010231985503590570264392472490535242530355316365365226217037358657879396744991648407424827432370733897935377836866328107567 * 1413132306882699731445071468589777349974102610554665378930625361822266732677049970284679470128473317557821361065030597851347954907252997226067486574025361063936 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G024082P04LogY * q11EdgeS002G024082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G024082P04LogY) * q11EdgeS002G024082P04LogP6) / ((1 : Rat) - (q11EdgeS002G024082P04LogY ^ 2))))) = N3.frac (-41842925561212066025890085636348298919210621163941161688632692398798075653270739000501481633596999152545867322453498039069482877374346273189310425133611370707955) (108811187629967879321270503081412855948005901012709234177658152860314538416132847711920319199892445451952244802007356034553792527858480786407196466199952801923072) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G024082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (108811187629967879321270503081412855948005901012709234177658152860314538416132847711920319199892445451952244802007356034553792527858480786407196466199952801923072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (51885217490180911694178821125704219793322515970568291748837543897778767784181999069175872421213362432457086945537260072018524421624412911609266503429390336000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-41842925561212066025890085636348298919210621163941161688632692398798075653270739000501481633596999152545867322453498039069482877374346273189310425133611370707955 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 108811187629967879321270503081412855948005901012709234177658152860314538416132847711920319199892445451952244802007356034553792527858480786407196466199952801923072) * (51885217490180911694178821125704219793322515970568291748837543897778767784181999069175872421213362432457086945537260072018524421624412911609266503429390336000000000000000000000 : Int) = (51975922716603660730998542307098970273950748342204839794721953621672462788896835508347817743239754586872836646717550542297307288914975891237463918703063991979541766739435828849 : Int) * 108811187629967879321270503081412855948005901012709234177658152860314538416132847711920319199892445451952244802007356034553792527858480786407196466199952801923072 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G024082P04LogY * q11EdgeS002G024082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G024082P04LogY) * q11EdgeS002G024082P04LogP6) / ((1 : Rat) - (q11EdgeS002G024082P04LogY ^ 2))))) + ((q11EdgeS002G024082P04LogK : Rat) * L2.lo)) = N3.frac (51975922716603660730998542307098970273950748342204839794721953621672462788896835508347817743239754586872836646717550542297307288914975891237463918703063991979541766739435828849) (51885217490180911694178821125704219793322515970568291748837543897778767784181999069175872421213362432457086945537260072018524421624412911609266503429390336000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (22035805312843010231985503590570264392472490535242530355316365365226217037358657879396744991648407424827432370733897935377836866328107567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1413132306882699731445071468589777349974102610554665378930625361822266732677049970284679470128473317557821361065030597851347954907252997226067486574025361063936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (108811187629967879321270503081412855948005901012709234177658152860314538416132847711920319199892445451952244802007356034553792527858480786407196466199952801923072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-8473784538028647233192116688390798229844254219091105055222031813939469323574442908377810625789622267302098945157175083282901849384937880 : Int) * 1413132306882699731445071468589777349974102610554665378930625361822266732677049970284679470128473317557821361065030597851347954907252997226067486574025361063936 + (1227810233416732826479595743220774042845035340039053147227973480491641035713846906496810821023106872996280758776044401486542969282442545422659912109375 : Int) * 22035805312843010231985503590570264392472490535242530355316365365226217037358657879396744991648407424827432370733897935377836866328107567) * (108811187629967879321270503081412855948005901012709234177658152860314538416132847711920319199892445451952244802007356034553792527858480786407196466199952801923072 : Int) = (-41842925372129290079713230358490554463211418565805719322618507725690159657558019500569058033088132714987408881026261187558645048446729003693158430043984905864205 : Int) * 22035805312843010231985503590570264392472490535242530355316365365226217037358657879396744991648407424827432370733897935377836866328107567 * 1413132306882699731445071468589777349974102610554665378930625361822266732677049970284679470128473317557821361065030597851347954907252997226067486574025361063936 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G024082P04LogY * q11EdgeS002G024082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G024082P04LogY) * q11EdgeS002G024082P04LogP6) / ((1 : Rat) - (q11EdgeS002G024082P04LogY ^ 2))))) = N3.frac (-41842925372129290079713230358490554463211418565805719322618507725690159657558019500569058033088132714987408881026261187558645048446729003693158430043984905864205) (108811187629967879321270503081412855948005901012709234177658152860314538416132847711920319199892445451952244802007356034553792527858480786407196466199952801923072) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (108811187629967879321270503081412855948005901012709234177658152860314538416132847711920319199892445451952244802007356034553792527858480786407196466199952801923072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (748503002561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (108811187629967879321270503081412855948005901012709234177658152860314538416132847711920319199892445451952244802007356034553792527858480786407196466199952801923072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-41842925372129290079713230358490554463211418565805719322618507725690159657558019500569058033088132714987408881026261187558645048446729003693158430043984905864205 : Int) * 748503002561 + (1 : Int) * 108811187629967879321270503081412855948005901012709234177658152860314538416132847711920319199892445451952244802007356034553792527858480786407196466199952801923072) * (108811187629967879321270503081412855948005901012709234177658152860314538416132847711920319199892445451952244802007356034553792527858480786407196466199952801923072 : Int) = (-41842925371983918334699956075899469236611600541528098603880276117414645726328988540721756740317119494715308985187360860427579951510716617270217227193422147978253 : Int) * 108811187629967879321270503081412855948005901012709234177658152860314538416132847711920319199892445451952244802007356034553792527858480786407196466199952801923072 * 748503002561 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G024082P04LogY * q11EdgeS002G024082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G024082P04LogY) * q11EdgeS002G024082P04LogP6) / ((1 : Rat) - (q11EdgeS002G024082P04LogY ^ 2))))) + ((q11EdgeS002G024082P04LogUp - q11EdgeS002G024082P04LogDown) / q11EdgeS002G024082P04LogDown)) = N3.frac (-41842925371983918334699956075899469236611600541528098603880276117414645726328988540721756740317119494715308985187360860427579951510716617270217227193422147978253) (108811187629967879321270503081412855948005901012709234177658152860314538416132847711920319199892445451952244802007356034553792527858480786407196466199952801923072) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G024082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (108811187629967879321270503081412855948005901012709234177658152860314538416132847711920319199892445451952244802007356034553792527858480786407196466199952801923072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (51885217490180911694178821125704219793322515970568291748837543897778767784181999069175872421213362432457086945537260072018524421624412911609266503429390336000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-41842925371983918334699956075899469236611600541528098603880276117414645726328988540721756740317119494715308985187360860427579951510716617270217227193422147978253 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 108811187629967879321270503081412855948005901012709234177658152860314538416132847711920319199892445451952244802007356034553792527858480786407196466199952801923072) * (51885217490180911694178821125704219793322515970568291748837543897778767784181999069175872421213362432457086945537260072018524421624412911609266503429390336000000000000000000000 : Int) = (51975922806834672928210643259108536314581833560909010401644307405951736964205571720839975665084306318580599830151999771321148868098384803890529019847809906583021339480181328271 : Int) * 108811187629967879321270503081412855948005901012709234177658152860314538416132847711920319199892445451952244802007356034553792527858480786407196466199952801923072 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G024082P04LogY * q11EdgeS002G024082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G024082P04LogY) * q11EdgeS002G024082P04LogP6) / ((1 : Rat) - (q11EdgeS002G024082P04LogY ^ 2))))) + ((q11EdgeS002G024082P04LogUp - q11EdgeS002G024082P04LogDown) / q11EdgeS002G024082P04LogDown)) + ((q11EdgeS002G024082P04LogK : Rat) * L2.hi)) = N3.frac (51975922806834672928210643259108536314581833560909010401644307405951736964205571720839975665084306318580599830151999771321148868098384803890529019847809906583021339480181328271) (51885217490180911694178821125704219793322515970568291748837543897778767784181999069175872421213362432457086945537260072018524421624412911609266503429390336000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (51885217490180911694178821125704219793322515970568291748837543897778767784181999069175872421213362432457086945537260072018524421624412911609266503429390336000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1101433783179 : Int) * 51885217490180911694178821125704219793322515970568291748837543897778767784181999069175872421213362432457086945537260072018524421624412911609266503429390336000000000000000000000 ≤ (51975922716603660730998542307098970273950748342204839794721953621672462788896835508347817743239754586872836646717550542297307288914975891237463918703063991979541766739435828849 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17286100129956089738864958721271712645296284018490869086914177222242040485387836642032988118831887958121552239478523097594673179691354301799045342136618294255984229659730509824 rfl
  have hInt115 : (51975922716603660730998542307098970273950748342204839794721953621672462788896835508347817743239754586872836646717550542297307288914975891237463918703063991979541766739435828849 : Int) * 1099511627776 < ((1101433783179 : Int)+1) * 51885217490180911694178821125704219793322515970568291748837543897778767784181999069175872421213362432457086945537260072018524421624412911609266503429390336000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34599117360224821955313862404432507148026231952077422661923366675536727298794162427142884302381474474335534706058736974423851241933058609810221161292772041744015770340269490175 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G024082P04LogY * q11EdgeS002G024082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G024082P04LogY) * q11EdgeS002G024082P04LogP6) / ((1 : Rat) - (q11EdgeS002G024082P04LogY ^ 2))))) + ((q11EdgeS002G024082P04LogK : Rat) * L2.lo))) = N3.frac (1101433783179) 1099511627776 := root129_rdn_cert (1101433783179 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (51885217490180911694178821125704219793322515970568291748837543897778767784181999069175872421213362432457086945537260072018524421624412911609266503429390336000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1101433785092 : Int)-1) * 51885217490180911694178821125704219793322515970568291748837543897778767784181999069175872421213362432457086945537260072018524421624412911609266503429390336000000000000000000000 < (51975922806834672928210643259108536314581833560909010401644307405951736964205571720839975665084306318580599830151999771321148868098384803890529019847809906583021339480181328271 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22797355736840377337836182032459330935441333709128108303788552142746577480055198659921381725925247254106262370269543638876309437611679420239152340740010479998065938889017655295 rfl
  have hInt119 : (51975922806834672928210643259108536314581833560909010401644307405951736964205571720839975665084306318580599830151999771321148868098384803890529019847809906583021339480181328271 : Int) * 1099511627776 ≤ (1101433785092 : Int) * 51885217490180911694178821125704219793322515970568291748837543897778767784181999069175872421213362432457086945537260072018524421624412911609266503429390336000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29087861753340534356342639093244888857881182261440183445048991755032190304126800409254490695288115178350824575267716433142214984012733491370114162689379856001934061110982344704 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G024082P04LogY * q11EdgeS002G024082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G024082P04LogY) * q11EdgeS002G024082P04LogP6) / ((1 : Rat) - (q11EdgeS002G024082P04LogY ^ 2))))) + ((q11EdgeS002G024082P04LogUp - q11EdgeS002G024082P04LogDown) / q11EdgeS002G024082P04LogDown)) + ((q11EdgeS002G024082P04LogK : Rat) * L2.hi))) = N3.frac (1101433785092) 1099511627776 := root129_rup_cert (1101433785092 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G024082P04LogPositive.lo = N3.frac (1101433783179) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G024082P04LogPositive.hi = N3.frac (275358446273) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1101433783179 : Int) * 1099511627776 = (1101433783179 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G024082P04LogY * q11EdgeS002G024082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G024082P04LogY) * q11EdgeS002G024082P04LogP6) / ((1 : Rat) - (q11EdgeS002G024082P04LogY ^ 2))))) + ((q11EdgeS002G024082P04LogK : Rat) * L2.lo))) = q11EdgeS002G024082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1101433785092 : Int) * 274877906944 = (275358446273 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G024082P04LogY * q11EdgeS002G024082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G024082P04LogY) * q11EdgeS002G024082P04LogP6) / ((1 : Rat) - (q11EdgeS002G024082P04LogY ^ 2))))) + ((q11EdgeS002G024082P04LogUp - q11EdgeS002G024082P04LogDown) / q11EdgeS002G024082P04LogDown)) + ((q11EdgeS002G024082P04LogK : Rat) * L2.hi))) = q11EdgeS002G024082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G024082P04LogValue : QI := ⟨((1101433783179 : Rat) / 1099511627776), ((275358446273 : Rat) / 274877906944)⟩
theorem q11EdgeS002G024082P04LogValue_exact : logI q11EdgeS002G024082P04LogArgument = q11EdgeS002G024082P04LogValue := by
  refine q11LogI082_exact q11EdgeS002G024082P04LogArgument q11EdgeS002G024082P04LogK q11EdgeS002G024082P04LogPositive q11EdgeS002G024082P04LogValue q11EdgeS002G024082P04LogK_exact q11EdgeS002G024082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G024082P04LogArgument = N3.frac (6895719845454108550635517002564132233401) (2532362637831237526480028559360025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2532362637831237526480028559360025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2532362637831237526480028559360024999999 rfl
  have hInt7 : (0 : Int) * 2532362637831237526480028559360025000000 < (6895719845454108550635517002564132233401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6895719845454108550635517002564132233400 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G024082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G024082P04LogPositive.lo = N3.frac (1101433783179) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G024082P04LogPositive.hi = N3.frac (275358446273) (274877906944) := rfl
  have hBridge11 : q11EdgeS002G024082P04LogValue.lo = N3.frac (1101433783179) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G024082P04LogValue.hi = N3.frac (275358446273) (274877906944) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1101433783179 : Int) * 1099511627776 = (1101433783179 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G024082P04LogPositive.lo = q11EdgeS002G024082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (275358446273 : Int) * 274877906944 = (275358446273 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS002G024082P04LogPositive.hi = q11EdgeS002G024082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G024082P04AtanMagnitude : Rat := ((82529608296534265451 : Rat) / 9196934265000000000)
def q11EdgeS002G024082P04AtanReduced : Rat := ((9196934265000000000 : Rat) / 82529608296534265451)
def q11EdgeS002G024082P04AtanRatio : Rat := ((9196934265000000000 : Rat) / 82529608296534265451)
def q11EdgeS002G024082P04AtanDown : Rat := ((122527373787 : Rat) / 1099511627776)
def q11EdgeS002G024082P04AtanUp : Rat := ((30631843447 : Rat) / 274877906944)
def q11EdgeS002G024082P04AtanIndex : Nat := 0
theorem q11EdgeS002G024082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G024082P04AtanArgument = q11EdgeS002G024082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS002G024082P04AtanArgument = N3.frac (82529608296534265451) (9196934265000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (9196934265000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9196934264999999999 rfl
  have hInt5 : (0 : Int) * 9196934265000000000 ≤ (82529608296534265451 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 82529608296534265451 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G024082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G024082P04AtanMagnitude = N3.frac (82529608296534265451) (9196934265000000000) := rfl
  have hInt8 : (9196934265000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9196934265000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (82529608296534265451 : Int) * 9196934265000000000 = (82529608296534265451 : Int) * 9196934265000000000 := rfl
  have hBridge11 : q11EdgeS002G024082P04AtanArgument = q11EdgeS002G024082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G024082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS002G024082P04AtanMagnitude = q11EdgeS002G024082P04AtanReduced := by
  have hBridge1 : q11EdgeS002G024082P04AtanMagnitude = N3.frac (82529608296534265451) (9196934265000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (9196934265000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9196934264999999999 rfl
  have hInt5 : (1 : Int) * 9196934265000000000 < (82529608296534265451 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73332674031534265450 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G024082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (9196934265000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (82529608296534265451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (82529608296534265451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 9196934265000000000 * (82529608296534265451 : Int) = (9196934265000000000 : Int) * 1 * (82529608296534265451 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G024082P04AtanMagnitude) = N3.frac (9196934265000000000) (82529608296534265451) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G024082P04AtanReduced = N3.frac (9196934265000000000) (82529608296534265451) := rfl
  have hInt14 : (82529608296534265451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (82529608296534265451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9196934265000000000 : Int) * 82529608296534265451 = (9196934265000000000 : Int) * 82529608296534265451 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G024082P04AtanMagnitude) = q11EdgeS002G024082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G024082P04AtanIndex_exact : atIdx q11EdgeS002G024082P04AtanReduced = q11EdgeS002G024082P04AtanIndex := by
  have hBridge1 : q11EdgeS002G024082P04AtanReduced = N3.frac (9196934265000000000) (82529608296534265451) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (82529608296534265451 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82529608296534265450 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (9196934265000000000 : Int) * 8 < (1 : Int) * 82529608296534265451 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8954134176534265450 rfl
  have hBridge13 : q11EdgeS002G024082P04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G024082P04AtanIndex]
theorem q11EdgeS002G024082P04AtanRatio_exact : (q11EdgeS002G024082P04AtanReduced - (q11EdgeS002G024082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS002G024082P04AtanReduced * ((q11EdgeS002G024082P04AtanIndex : Rat) / 4)) = q11EdgeS002G024082P04AtanRatio := by
  have hBridge1 : q11EdgeS002G024082P04AtanReduced = N3.frac (9196934265000000000) (82529608296534265451) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G024082P04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G024082P04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G024082P04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G024082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (82529608296534265451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (82529608296534265451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((9196934265000000000 : Int) * 1 - (0 : Int) * 82529608296534265451) * (82529608296534265451 : Int) = (9196934265000000000 : Int) * 82529608296534265451 * 1 := rfl
  have hBridge16 : (q11EdgeS002G024082P04AtanReduced - ((q11EdgeS002G024082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (9196934265000000000) (82529608296534265451) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (82529608296534265451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9196934265000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 82529608296534265451 * 1 := rfl
  have hBridge22 : (q11EdgeS002G024082P04AtanReduced * ((q11EdgeS002G024082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G024082P04AtanReduced * ((q11EdgeS002G024082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (82529608296534265451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (82529608296534265451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (9196934265000000000 : Int) * 1 * (82529608296534265451 : Int) = (9196934265000000000 : Int) * 82529608296534265451 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G024082P04AtanReduced - ((q11EdgeS002G024082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G024082P04AtanReduced * ((q11EdgeS002G024082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (9196934265000000000) (82529608296534265451) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G024082P04AtanRatio = N3.frac (9196934265000000000) (82529608296534265451) := rfl
  have hInt35 : (82529608296534265451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (82529608296534265451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (9196934265000000000 : Int) * 82529608296534265451 = (9196934265000000000 : Int) * 82529608296534265451 := rfl
  have hBridge38 : ((q11EdgeS002G024082P04AtanReduced - ((q11EdgeS002G024082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G024082P04AtanReduced * ((q11EdgeS002G024082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G024082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G024082P04AtanDown_exact : rdn q11EdgeS002G024082P04AtanRatio = q11EdgeS002G024082P04AtanDown := by
  have hBridge1 : q11EdgeS002G024082P04AtanRatio = N3.frac (9196934265000000000) (82529608296534265451) := rfl
  have hInt2 : 0 < (82529608296534265451 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (122527373787 : Int) * 82529608296534265451 ≤ (9196934265000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14869865071842867063 rfl
  have hInt4 : (9196934265000000000 : Int) * 1099511627776 < ((122527373787 : Int)+1) * 82529608296534265451 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67659743224691398387 rfl
  have hBridge5 : (rdn q11EdgeS002G024082P04AtanRatio) = N3.frac (122527373787) 1099511627776 := root129_rdn_cert (122527373787 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G024082P04AtanDown = N3.frac (122527373787) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (122527373787 : Int) * 1099511627776 = (122527373787 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G024082P04AtanRatio) = q11EdgeS002G024082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G024082P04AtanUp_exact : rup q11EdgeS002G024082P04AtanRatio = q11EdgeS002G024082P04AtanUp := by
  have hBridge1 : q11EdgeS002G024082P04AtanRatio = N3.frac (9196934265000000000) (82529608296534265451) := rfl
  have hInt2 : 0 < (82529608296534265451 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((122527373788 : Int)-1) * 82529608296534265451 < (9196934265000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14869865071842867062 rfl
  have hInt4 : (9196934265000000000 : Int) * 1099511627776 ≤ (122527373788 : Int) * 82529608296534265451 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 67659743224691398388 rfl
  have hBridge5 : (rup q11EdgeS002G024082P04AtanRatio) = N3.frac (122527373788) 1099511627776 := root129_rup_cert (122527373788 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G024082P04AtanUp = N3.frac (30631843447) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (122527373788 : Int) * 274877906944 = (30631843447 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G024082P04AtanRatio) = q11EdgeS002G024082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G024082P04AtanH0 : Rat := ((141440181473771184041041605329585602044239841557519844144211781486298530130001550181770420147799946634327174210608351418851 : Rat) / (55 * 2 ^ 400))
def q11EdgeS002G024082P04AtanH1 : Rat := ((116611632530362091674701049172906877105849575926278952420740843678083452542470827979766576796511023 : Rat) / (165 * 2 ^ 320))
def q11EdgeS002G024082P04AtanH2 : Rat := ((19264568740663485719384238840016698758849929951621281546836890773984581651 : Rat) / (55 * 2 ^ 240))
def q11EdgeS002G024082P04AtanH3 : Rat := ((15922816234620606007090839846018287589708969326231 : Rat) / (77 * 2 ^ 160))
def q11EdgeS002G024082P04AtanH4 : Rat := ((13163067399816667989275615 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G024082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G024082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G024082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G024082P04AtanP1 : Rat := ((15012957327139214721369 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G024082P04AtanP2 : Rat := ((225388887706503034271425364779971848305234161 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G024082P04AtanP3 : Rat := ((3383753753149102405114657186272575642944120696689124755587915486409 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G024082P04AtanP4 : Rat := ((50800150701574634612265375177384553078584562814749781934246962658002417348966949041373921 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G024082P04AtanP5 : Rat := ((762660494694981229964980190964823858392962358605789223434565239519382487508153627660895118874454059064958017849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G024082P04AtanP6 : Rat := ((11449789461950636654798326825927471175037807051592324593443406323752809159374364557106650976675229144355391497738260528749531063715281 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G024082P04AtanH6_exact : hsum (-q11EdgeS002G024082P04AtanDown ^ 2) 6 0 = q11EdgeS002G024082P04AtanH6 := by
  have hBridge1 : q11EdgeS002G024082P04AtanDown = N3.frac (122527373787) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (122527373787 : Int) * (122527373787 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15012957327139214721369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G024082P04AtanDown * q11EdgeS002G024082P04AtanDown) = N3.frac (15012957327139214721369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P04AtanDown ^ 2) = (q11EdgeS002G024082P04AtanDown * q11EdgeS002G024082P04AtanDown) := pow_two q11EdgeS002G024082P04AtanDown
  have hBridge8 : (q11EdgeS002G024082P04AtanDown ^ 2) = N3.frac (15012957327139214721369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G024082P04AtanDown ^ 2)) = N3.frac (-15012957327139214721369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15012957327139214721369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G024082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G024082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G024082P04AtanH5_exact : hsum (-q11EdgeS002G024082P04AtanDown ^ 2) 5 1 = q11EdgeS002G024082P04AtanH5 := by
  have hBridge1 : q11EdgeS002G024082P04AtanDown = N3.frac (122527373787) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (122527373787 : Int) * (122527373787 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15012957327139214721369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G024082P04AtanDown * q11EdgeS002G024082P04AtanDown) = N3.frac (15012957327139214721369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P04AtanDown ^ 2) = (q11EdgeS002G024082P04AtanDown * q11EdgeS002G024082P04AtanDown) := pow_two q11EdgeS002G024082P04AtanDown
  have hBridge8 : (q11EdgeS002G024082P04AtanDown ^ 2) = N3.frac (15012957327139214721369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G024082P04AtanDown ^ 2)) = N3.frac (-15012957327139214721369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15012957327139214721369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G024082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G024082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-15012957327139214721369 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G024082P04AtanDown ^ 2)) * q11EdgeS002G024082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G024082P04AtanDown ^ 2)) * q11EdgeS002G024082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G024082P04AtanDown ^ 2)) * q11EdgeS002G024082P04AtanH6)) = q11EdgeS002G024082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G024082P04AtanDown ^ 2) 5 0 q11EdgeS002G024082P04AtanH6 q11EdgeS002G024082P04AtanH5 q11EdgeS002G024082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d742699ff61a1c95 : q11EdgeS002G024082P04AtanH4 = N3.frac (13163067399816667989275615) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G024082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082P04AtanH4_exact : hsum (-q11EdgeS002G024082P04AtanDown ^ 2) 4 2 = q11EdgeS002G024082P04AtanH4 := by
  have hBridge1 : q11EdgeS002G024082P04AtanDown = N3.frac (122527373787) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (122527373787 : Int) * (122527373787 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15012957327139214721369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G024082P04AtanDown * q11EdgeS002G024082P04AtanDown) = N3.frac (15012957327139214721369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P04AtanDown ^ 2) = (q11EdgeS002G024082P04AtanDown * q11EdgeS002G024082P04AtanDown) := pow_two q11EdgeS002G024082P04AtanDown
  have hBridge8 : (q11EdgeS002G024082P04AtanDown ^ 2) = N3.frac (15012957327139214721369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G024082P04AtanDown ^ 2)) = N3.frac (-15012957327139214721369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15012957327139214721369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G024082P04AtanH4 = N3.frac (13163067399816667989275615) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d742699ff61a1c95
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G024082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-15012957327139214721369 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-15012957327139214721369 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G024082P04AtanDown ^ 2)) * q11EdgeS002G024082P04AtanH5) = N3.frac (-15012957327139214721369) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-15012957327139214721369 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13163067399816667989275615 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G024082P04AtanDown ^ 2)) * q11EdgeS002G024082P04AtanH5)) = N3.frac (13163067399816667989275615) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13163067399816667989275615 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13163067399816667989275615 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G024082P04AtanDown ^ 2)) * q11EdgeS002G024082P04AtanH5)) = q11EdgeS002G024082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G024082P04AtanDown ^ 2) 4 1 q11EdgeS002G024082P04AtanH5 q11EdgeS002G024082P04AtanH4 q11EdgeS002G024082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_3ce4445b3b47ea02 : q11EdgeS002G024082P04AtanH3 = N3.frac (15922816234620606007090839846018287589708969326231) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G024082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082P04AtanH3_exact : hsum (-q11EdgeS002G024082P04AtanDown ^ 2) 3 3 = q11EdgeS002G024082P04AtanH3 := by
  have hBridge1 : q11EdgeS002G024082P04AtanDown = N3.frac (122527373787) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (122527373787 : Int) * (122527373787 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15012957327139214721369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G024082P04AtanDown * q11EdgeS002G024082P04AtanDown) = N3.frac (15012957327139214721369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P04AtanDown ^ 2) = (q11EdgeS002G024082P04AtanDown * q11EdgeS002G024082P04AtanDown) := pow_two q11EdgeS002G024082P04AtanDown
  have hBridge8 : (q11EdgeS002G024082P04AtanDown ^ 2) = N3.frac (15012957327139214721369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G024082P04AtanDown ^ 2)) = N3.frac (-15012957327139214721369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15012957327139214721369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G024082P04AtanH3 = N3.frac (15922816234620606007090839846018287589708969326231) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3ce4445b3b47ea02
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G024082P04AtanH4 = N3.frac (13163067399816667989275615) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d742699ff61a1c95
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-15012957327139214721369 : Int) * (13163067399816667989275615 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-21957396574189441878527616265832232358041235215 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G024082P04AtanDown ^ 2)) * q11EdgeS002G024082P04AtanH4) = N3.frac (-21957396574189441878527616265832232358041235215) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-21957396574189441878527616265832232358041235215 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15922816234620606007090839846018287589708969326231 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G024082P04AtanDown ^ 2)) * q11EdgeS002G024082P04AtanH4)) = N3.frac (15922816234620606007090839846018287589708969326231) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15922816234620606007090839846018287589708969326231 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15922816234620606007090839846018287589708969326231 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G024082P04AtanDown ^ 2)) * q11EdgeS002G024082P04AtanH4)) = q11EdgeS002G024082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G024082P04AtanDown ^ 2) 3 2 q11EdgeS002G024082P04AtanH4 q11EdgeS002G024082P04AtanH3 q11EdgeS002G024082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_2a22d9baae335b56 : q11EdgeS002G024082P04AtanH2 = N3.frac (19264568740663485719384238840016698758849929951621281546836890773984581651) (((55 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G024082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082P04AtanH2_exact : hsum (-q11EdgeS002G024082P04AtanDown ^ 2) 2 4 = q11EdgeS002G024082P04AtanH2 := by
  have hBridge1 : q11EdgeS002G024082P04AtanDown = N3.frac (122527373787) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (122527373787 : Int) * (122527373787 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15012957327139214721369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G024082P04AtanDown * q11EdgeS002G024082P04AtanDown) = N3.frac (15012957327139214721369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P04AtanDown ^ 2) = (q11EdgeS002G024082P04AtanDown * q11EdgeS002G024082P04AtanDown) := pow_two q11EdgeS002G024082P04AtanDown
  have hBridge8 : (q11EdgeS002G024082P04AtanDown ^ 2) = N3.frac (15012957327139214721369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G024082P04AtanDown ^ 2)) = N3.frac (-15012957327139214721369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15012957327139214721369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G024082P04AtanH2 = N3.frac (19264568740663485719384238840016698758849929951621281546836890773984581651) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2a22d9baae335b56
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G024082P04AtanH3 = N3.frac (15922816234620606007090839846018287589708969326231) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3ce4445b3b47ea02
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-15012957327139214721369 : Int) * (15922816234620606007090839846018287589708969326231 : Int) * (((11 * 2 ^ 240 : Nat) : Int) : Int) = (-34149794379748381206406733631080983050478582802105398500155488046847177 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G024082P04AtanDown ^ 2)) * q11EdgeS002G024082P04AtanH3) = N3.frac (-34149794379748381206406733631080983050478582802105398500155488046847177) (((11 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 240 : Nat) : Int) + (-34149794379748381206406733631080983050478582802105398500155488046847177 : Int) * 5) * (((55 * 2 ^ 240 : Nat) : Int) : Int) = (19264568740663485719384238840016698758849929951621281546836890773984581651 : Int) * 5 * ((11 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G024082P04AtanDown ^ 2)) * q11EdgeS002G024082P04AtanH3)) = N3.frac (19264568740663485719384238840016698758849929951621281546836890773984581651) (((55 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (19264568740663485719384238840016698758849929951621281546836890773984581651 : Int) * ((55 * 2 ^ 240 : Nat) : Int) = (19264568740663485719384238840016698758849929951621281546836890773984581651 : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G024082P04AtanDown ^ 2)) * q11EdgeS002G024082P04AtanH3)) = q11EdgeS002G024082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G024082P04AtanDown ^ 2) 2 3 q11EdgeS002G024082P04AtanH3 q11EdgeS002G024082P04AtanH2 q11EdgeS002G024082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_2dfc06f25e68b037 : q11EdgeS002G024082P04AtanH1 = N3.frac (116611632530362091674701049172906877105849575926278952420740843678083452542470827979766576796511023) (((165 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G024082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082P04AtanH1_exact : hsum (-q11EdgeS002G024082P04AtanDown ^ 2) 1 5 = q11EdgeS002G024082P04AtanH1 := by
  have hBridge1 : q11EdgeS002G024082P04AtanDown = N3.frac (122527373787) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (122527373787 : Int) * (122527373787 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15012957327139214721369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G024082P04AtanDown * q11EdgeS002G024082P04AtanDown) = N3.frac (15012957327139214721369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P04AtanDown ^ 2) = (q11EdgeS002G024082P04AtanDown * q11EdgeS002G024082P04AtanDown) := pow_two q11EdgeS002G024082P04AtanDown
  have hBridge8 : (q11EdgeS002G024082P04AtanDown ^ 2) = N3.frac (15012957327139214721369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G024082P04AtanDown ^ 2)) = N3.frac (-15012957327139214721369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15012957327139214721369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G024082P04AtanH1 = N3.frac (116611632530362091674701049172906877105849575926278952420740843678083452542470827979766576796511023) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2dfc06f25e68b037
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G024082P04AtanH2 = N3.frac (19264568740663485719384238840016698758849929951621281546836890773984581651) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2a22d9baae335b56
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-15012957327139214721369 : Int) * (19264568740663485719384238840016698758849929951621281546836890773984581651 : Int) * (((55 * 2 ^ 320 : Nat) : Int) : Int) = (-289218148429320952341714888806163065766390934445649975448814917379544125154800757165445995000219 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G024082P04AtanDown ^ 2)) * q11EdgeS002G024082P04AtanH2) = N3.frac (-289218148429320952341714888806163065766390934445649975448814917379544125154800757165445995000219) (((55 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 320 : Nat) : Int) + (-289218148429320952341714888806163065766390934445649975448814917379544125154800757165445995000219 : Int) * 3) * (((165 * 2 ^ 320 : Nat) : Int) : Int) = (116611632530362091674701049172906877105849575926278952420740843678083452542470827979766576796511023 : Int) * 3 * ((55 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G024082P04AtanDown ^ 2)) * q11EdgeS002G024082P04AtanH2)) = N3.frac (116611632530362091674701049172906877105849575926278952420740843678083452542470827979766576796511023) (((165 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt31 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt32 : (116611632530362091674701049172906877105849575926278952420740843678083452542470827979766576796511023 : Int) * ((165 * 2 ^ 320 : Nat) : Int) = (116611632530362091674701049172906877105849575926278952420740843678083452542470827979766576796511023 : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G024082P04AtanDown ^ 2)) * q11EdgeS002G024082P04AtanH2)) = q11EdgeS002G024082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G024082P04AtanDown ^ 2) 1 4 q11EdgeS002G024082P04AtanH2 q11EdgeS002G024082P04AtanH1 q11EdgeS002G024082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a8c42d83c6356bef : q11EdgeS002G024082P04AtanH0 = N3.frac (141440181473771184041041605329585602044239841557519844144211781486298530130001550181770420147799946634327174210608351418851) (((55 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G024082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082P04AtanH0_exact : hsum (-q11EdgeS002G024082P04AtanDown ^ 2) 0 6 = q11EdgeS002G024082P04AtanH0 := by
  have hBridge1 : q11EdgeS002G024082P04AtanDown = N3.frac (122527373787) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (122527373787 : Int) * (122527373787 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15012957327139214721369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G024082P04AtanDown * q11EdgeS002G024082P04AtanDown) = N3.frac (15012957327139214721369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P04AtanDown ^ 2) = (q11EdgeS002G024082P04AtanDown * q11EdgeS002G024082P04AtanDown) := pow_two q11EdgeS002G024082P04AtanDown
  have hBridge8 : (q11EdgeS002G024082P04AtanDown ^ 2) = N3.frac (15012957327139214721369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G024082P04AtanDown ^ 2)) = N3.frac (-15012957327139214721369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15012957327139214721369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G024082P04AtanH0 = N3.frac (141440181473771184041041605329585602044239841557519844144211781486298530130001550181770420147799946634327174210608351418851) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a8c42d83c6356bef
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G024082P04AtanH1 = N3.frac (116611632530362091674701049172906877105849575926278952420740843678083452542470827979766576796511023) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2dfc06f25e68b037
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt22 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-15012957327139214721369 : Int) * (116611632530362091674701049172906877105849575926278952420740843678083452542470827979766576796511023 : Int) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (-583561821008788390033949130580051043893977048087449061474483123437089080924715522860074282607634094647500247892760716829 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G024082P04AtanDown ^ 2)) * q11EdgeS002G024082P04AtanH1) = N3.frac (-583561821008788390033949130580051043893977048087449061474483123437089080924715522860074282607634094647500247892760716829) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 400 : Nat) : Int) + (-583561821008788390033949130580051043893977048087449061474483123437089080924715522860074282607634094647500247892760716829 : Int) * 1) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (141440181473771184041041605329585602044239841557519844144211781486298530130001550181770420147799946634327174210608351418851 : Int) * 1 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G024082P04AtanDown ^ 2)) * q11EdgeS002G024082P04AtanH1)) = N3.frac (141440181473771184041041605329585602044239841557519844144211781486298530130001550181770420147799946634327174210608351418851) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (141440181473771184041041605329585602044239841557519844144211781486298530130001550181770420147799946634327174210608351418851 : Int) * ((55 * 2 ^ 400 : Nat) : Int) = (141440181473771184041041605329585602044239841557519844144211781486298530130001550181770420147799946634327174210608351418851 : Int) * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G024082P04AtanDown ^ 2)) * q11EdgeS002G024082P04AtanH1)) = q11EdgeS002G024082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G024082P04AtanDown ^ 2) 0 5 q11EdgeS002G024082P04AtanH1 q11EdgeS002G024082P04AtanH0 q11EdgeS002G024082P04AtanH1_exact hBridge33
theorem q11EdgeS002G024082P04AtanP0_exact : (q11EdgeS002G024082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G024082P04AtanP0 := by
  have hBridge1 : q11EdgeS002G024082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G024082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_93627c8f4416964c : q11EdgeS002G024082P04AtanP1 = N3.frac (15012957327139214721369) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G024082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082P04AtanP1_exact : (q11EdgeS002G024082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G024082P04AtanP1 := by
  have hBridge1 : q11EdgeS002G024082P04AtanP1 = N3.frac (15012957327139214721369) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_93627c8f4416964c
  have hBridge2 : q11EdgeS002G024082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G024082P04AtanDown = N3.frac (122527373787) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (122527373787 : Int) * (122527373787 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15012957327139214721369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G024082P04AtanDown * q11EdgeS002G024082P04AtanDown) = N3.frac (15012957327139214721369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082P04AtanDown ^ 2) = (q11EdgeS002G024082P04AtanDown * q11EdgeS002G024082P04AtanDown) := pow_two q11EdgeS002G024082P04AtanDown
  have hBridge10 : (q11EdgeS002G024082P04AtanDown ^ 2) = N3.frac (15012957327139214721369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (15012957327139214721369 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15012957327139214721369 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G024082P04AtanP0 * (q11EdgeS002G024082P04AtanDown ^ 2)) = N3.frac (15012957327139214721369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15012957327139214721369 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (15012957327139214721369 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G024082P04AtanP0 * (q11EdgeS002G024082P04AtanDown ^ 2)) = q11EdgeS002G024082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082P04AtanDown ^ 2) 0 q11EdgeS002G024082P04AtanP0 q11EdgeS002G024082P04AtanP1 q11EdgeS002G024082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_2f67ab26f6f557fe : q11EdgeS002G024082P04AtanP2 = N3.frac (225388887706503034271425364779971848305234161) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G024082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082P04AtanP2_exact : (q11EdgeS002G024082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G024082P04AtanP2 := by
  have hBridge1 : q11EdgeS002G024082P04AtanP2 = N3.frac (225388887706503034271425364779971848305234161) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2f67ab26f6f557fe
  have hBridge2 : q11EdgeS002G024082P04AtanP1 = N3.frac (15012957327139214721369) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_93627c8f4416964c
  have hBridge3 : q11EdgeS002G024082P04AtanDown = N3.frac (122527373787) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (122527373787 : Int) * (122527373787 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15012957327139214721369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G024082P04AtanDown * q11EdgeS002G024082P04AtanDown) = N3.frac (15012957327139214721369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082P04AtanDown ^ 2) = (q11EdgeS002G024082P04AtanDown * q11EdgeS002G024082P04AtanDown) := pow_two q11EdgeS002G024082P04AtanDown
  have hBridge10 : (q11EdgeS002G024082P04AtanDown ^ 2) = N3.frac (15012957327139214721369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15012957327139214721369 : Int) * (15012957327139214721369 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (225388887706503034271425364779971848305234161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G024082P04AtanP1 * (q11EdgeS002G024082P04AtanDown ^ 2)) = N3.frac (225388887706503034271425364779971848305234161) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (225388887706503034271425364779971848305234161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (225388887706503034271425364779971848305234161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G024082P04AtanP1 * (q11EdgeS002G024082P04AtanDown ^ 2)) = q11EdgeS002G024082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082P04AtanDown ^ 2) 1 q11EdgeS002G024082P04AtanP1 q11EdgeS002G024082P04AtanP2 q11EdgeS002G024082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_764a09f150cd1a7f : q11EdgeS002G024082P04AtanP3 = N3.frac (3383753753149102405114657186272575642944120696689124755587915486409) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G024082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082P04AtanP3_exact : (q11EdgeS002G024082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G024082P04AtanP3 := by
  have hBridge1 : q11EdgeS002G024082P04AtanP3 = N3.frac (3383753753149102405114657186272575642944120696689124755587915486409) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_764a09f150cd1a7f
  have hBridge2 : q11EdgeS002G024082P04AtanP2 = N3.frac (225388887706503034271425364779971848305234161) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2f67ab26f6f557fe
  have hBridge3 : q11EdgeS002G024082P04AtanDown = N3.frac (122527373787) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (122527373787 : Int) * (122527373787 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15012957327139214721369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G024082P04AtanDown * q11EdgeS002G024082P04AtanDown) = N3.frac (15012957327139214721369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082P04AtanDown ^ 2) = (q11EdgeS002G024082P04AtanDown * q11EdgeS002G024082P04AtanDown) := pow_two q11EdgeS002G024082P04AtanDown
  have hBridge10 : (q11EdgeS002G024082P04AtanDown ^ 2) = N3.frac (15012957327139214721369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (225388887706503034271425364779971848305234161 : Int) * (15012957327139214721369 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (3383753753149102405114657186272575642944120696689124755587915486409 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G024082P04AtanP2 * (q11EdgeS002G024082P04AtanDown ^ 2)) = N3.frac (3383753753149102405114657186272575642944120696689124755587915486409) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3383753753149102405114657186272575642944120696689124755587915486409 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (3383753753149102405114657186272575642944120696689124755587915486409 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G024082P04AtanP2 * (q11EdgeS002G024082P04AtanDown ^ 2)) = q11EdgeS002G024082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082P04AtanDown ^ 2) 2 q11EdgeS002G024082P04AtanP2 q11EdgeS002G024082P04AtanP3 q11EdgeS002G024082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_589d6fc3d149711b : q11EdgeS002G024082P04AtanP4 = N3.frac (50800150701574634612265375177384553078584562814749781934246962658002417348966949041373921) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G024082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082P04AtanP4_exact : (q11EdgeS002G024082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G024082P04AtanP4 := by
  have hBridge1 : q11EdgeS002G024082P04AtanP4 = N3.frac (50800150701574634612265375177384553078584562814749781934246962658002417348966949041373921) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_589d6fc3d149711b
  have hBridge2 : q11EdgeS002G024082P04AtanP3 = N3.frac (3383753753149102405114657186272575642944120696689124755587915486409) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_764a09f150cd1a7f
  have hBridge3 : q11EdgeS002G024082P04AtanDown = N3.frac (122527373787) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (122527373787 : Int) * (122527373787 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15012957327139214721369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G024082P04AtanDown * q11EdgeS002G024082P04AtanDown) = N3.frac (15012957327139214721369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082P04AtanDown ^ 2) = (q11EdgeS002G024082P04AtanDown * q11EdgeS002G024082P04AtanDown) := pow_two q11EdgeS002G024082P04AtanDown
  have hBridge10 : (q11EdgeS002G024082P04AtanDown ^ 2) = N3.frac (15012957327139214721369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3383753753149102405114657186272575642944120696689124755587915486409 : Int) * (15012957327139214721369 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (50800150701574634612265375177384553078584562814749781934246962658002417348966949041373921 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G024082P04AtanP3 * (q11EdgeS002G024082P04AtanDown ^ 2)) = N3.frac (50800150701574634612265375177384553078584562814749781934246962658002417348966949041373921) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (50800150701574634612265375177384553078584562814749781934246962658002417348966949041373921 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (50800150701574634612265375177384553078584562814749781934246962658002417348966949041373921 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G024082P04AtanP3 * (q11EdgeS002G024082P04AtanDown ^ 2)) = q11EdgeS002G024082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082P04AtanDown ^ 2) 3 q11EdgeS002G024082P04AtanP3 q11EdgeS002G024082P04AtanP4 q11EdgeS002G024082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_10ac6622c9db1c07 : q11EdgeS002G024082P04AtanP5 = N3.frac (762660494694981229964980190964823858392962358605789223434565239519382487508153627660895118874454059064958017849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G024082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082P04AtanP5_exact : (q11EdgeS002G024082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G024082P04AtanP5 := by
  have hBridge1 : q11EdgeS002G024082P04AtanP5 = N3.frac (762660494694981229964980190964823858392962358605789223434565239519382487508153627660895118874454059064958017849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_10ac6622c9db1c07
  have hBridge2 : q11EdgeS002G024082P04AtanP4 = N3.frac (50800150701574634612265375177384553078584562814749781934246962658002417348966949041373921) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_589d6fc3d149711b
  have hBridge3 : q11EdgeS002G024082P04AtanDown = N3.frac (122527373787) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (122527373787 : Int) * (122527373787 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15012957327139214721369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G024082P04AtanDown * q11EdgeS002G024082P04AtanDown) = N3.frac (15012957327139214721369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082P04AtanDown ^ 2) = (q11EdgeS002G024082P04AtanDown * q11EdgeS002G024082P04AtanDown) := pow_two q11EdgeS002G024082P04AtanDown
  have hBridge10 : (q11EdgeS002G024082P04AtanDown ^ 2) = N3.frac (15012957327139214721369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (50800150701574634612265375177384553078584562814749781934246962658002417348966949041373921 : Int) * (15012957327139214721369 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (762660494694981229964980190964823858392962358605789223434565239519382487508153627660895118874454059064958017849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G024082P04AtanP4 * (q11EdgeS002G024082P04AtanDown ^ 2)) = N3.frac (762660494694981229964980190964823858392962358605789223434565239519382487508153627660895118874454059064958017849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (762660494694981229964980190964823858392962358605789223434565239519382487508153627660895118874454059064958017849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (762660494694981229964980190964823858392962358605789223434565239519382487508153627660895118874454059064958017849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G024082P04AtanP4 * (q11EdgeS002G024082P04AtanDown ^ 2)) = q11EdgeS002G024082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082P04AtanDown ^ 2) 4 q11EdgeS002G024082P04AtanP4 q11EdgeS002G024082P04AtanP5 q11EdgeS002G024082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_11ad30aa992f3107 : q11EdgeS002G024082P04AtanP6 = N3.frac (11449789461950636654798326825927471175037807051592324593443406323752809159374364557106650976675229144355391497738260528749531063715281) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G024082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082P04AtanP6_exact : (q11EdgeS002G024082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G024082P04AtanP6 := by
  have hBridge1 : q11EdgeS002G024082P04AtanP6 = N3.frac (11449789461950636654798326825927471175037807051592324593443406323752809159374364557106650976675229144355391497738260528749531063715281) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_11ad30aa992f3107
  have hBridge2 : q11EdgeS002G024082P04AtanP5 = N3.frac (762660494694981229964980190964823858392962358605789223434565239519382487508153627660895118874454059064958017849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_10ac6622c9db1c07
  have hBridge3 : q11EdgeS002G024082P04AtanDown = N3.frac (122527373787) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (122527373787 : Int) * (122527373787 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15012957327139214721369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G024082P04AtanDown * q11EdgeS002G024082P04AtanDown) = N3.frac (15012957327139214721369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082P04AtanDown ^ 2) = (q11EdgeS002G024082P04AtanDown * q11EdgeS002G024082P04AtanDown) := pow_two q11EdgeS002G024082P04AtanDown
  have hBridge10 : (q11EdgeS002G024082P04AtanDown ^ 2) = N3.frac (15012957327139214721369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (762660494694981229964980190964823858392962358605789223434565239519382487508153627660895118874454059064958017849 : Int) * (15012957327139214721369 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (11449789461950636654798326825927471175037807051592324593443406323752809159374364557106650976675229144355391497738260528749531063715281 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G024082P04AtanP5 * (q11EdgeS002G024082P04AtanDown ^ 2)) = N3.frac (11449789461950636654798326825927471175037807051592324593443406323752809159374364557106650976675229144355391497738260528749531063715281) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11449789461950636654798326825927471175037807051592324593443406323752809159374364557106650976675229144355391497738260528749531063715281 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (11449789461950636654798326825927471175037807051592324593443406323752809159374364557106650976675229144355391497738260528749531063715281 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G024082P04AtanP5 * (q11EdgeS002G024082P04AtanDown ^ 2)) = q11EdgeS002G024082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082P04AtanDown ^ 2) 5 q11EdgeS002G024082P04AtanP5 q11EdgeS002G024082P04AtanP6 q11EdgeS002G024082P04AtanP5_exact hBridge19
def q11EdgeS002G024082P04AtanSeries : QI := ⟨((20951039858688636547539156883581645041700910859261193853591088916998419105183761423495317580184242607615824998364372620925598620297076541021614116368678917167 : Rat) / (55 * 2 ^ 520)), ((20951039858872203517010425434759168332923480121446421197878538952325681817668288238229698027931395077627294886484791872589070656665457027819200287005400361937 : Rat) / (55 * 2 ^ 520))⟩
def q11EdgeS002G024082P04AtanShifted : QI := ⟨((20951039858688636547539156883581645041700910859261193853591088916998419105183761423495317580184242607615824998364372620925598620297076541021614116368678917167 : Rat) / (55 * 2 ^ 520)), ((20951039858872203517010425434759168332923480121446421197878538952325681817668288238229698027931395077627294886484791872589070656665457027819200287005400361937 : Rat) / (55 * 2 ^ 520))⟩
def q11EdgeS002G024082P04AtanPositive : QI := ⟨((5256403565044789800026811338623990573791486188251607595929875193533610450874893345297115759500863542804745542154654560382376223239037722422283471006294654321625944329252403 : Rat) / (1049041748046875 * 2 ^ 520)), ((5256403565048291062127320566938304121441491159222885193579678305355680900823705172773090655654586881450267122635446973196952377550879860803815957807188103786313843516150221 : Rat) / (1049041748046875 * 2 ^ 520))⟩
def q11EdgeS002G024082P04AtanValue : QI := ⟨((1605084905515 : Rat) / 1099511627776), ((1605084905517 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_dd8c52556fa983c1 : q11EdgeS002G024082P04AtanSeries.lo = N3.frac (20951039858688636547539156883581645041700910859261193853591088916998419105183761423495317580184242607615824998364372620925598620297076541021614116368678917167) (((55 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G024082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_dfbe2971f2e90fe5 : q11EdgeS002G024082P04AtanSeries.hi = N3.frac (20951039858872203517010425434759168332923480121446421197878538952325681817668288238229698027931395077627294886484791872589070656665457027819200287005400361937) (((55 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G024082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082P04AtanSeries_exact : atser q11EdgeS002G024082P04AtanRatio = q11EdgeS002G024082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G024082P04AtanRatio q11EdgeS002G024082P04AtanDown q11EdgeS002G024082P04AtanUp q11EdgeS002G024082P04AtanH0 q11EdgeS002G024082P04AtanP6 q11EdgeS002G024082P04AtanSeries
    q11EdgeS002G024082P04AtanDown_exact q11EdgeS002G024082P04AtanUp_exact q11EdgeS002G024082P04AtanH0_exact q11EdgeS002G024082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G024082P04AtanDown = N3.frac (122527373787) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G024082P04AtanUp = N3.frac (30631843447) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G024082P04AtanH0 = N3.frac (141440181473771184041041605329585602044239841557519844144211781486298530130001550181770420147799946634327174210608351418851) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a8c42d83c6356bef
  have hBridge7 : q11EdgeS002G024082P04AtanP6 = N3.frac (11449789461950636654798326825927471175037807051592324593443406323752809159374364557106650976675229144355391497738260528749531063715281) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_11ad30aa992f3107
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (122527373787 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 122527373787 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G024082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt15 : (122527373787 : Int) * (141440181473771184041041605329585602044239841557519844144211781486298530130001550181770420147799946634327174210608351418851 : Int) * (((55 * 2 ^ 440 : Nat) : Int) : Int) = (17330293983937874403506273925036666391488006376795890204127820082660866420307381642011222062869519846962858279754676134961408275058737 : Int) * 1099511627776 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G024082P04AtanDown * q11EdgeS002G024082P04AtanH0) = N3.frac (17330293983937874403506273925036666391488006376795890204127820082660866420307381642011222062869519846962858279754676134961408275058737) (((55 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (122527373787 : Int) * (11449789461950636654798326825927471175037807051592324593443406323752809159374364557106650976675229144355391497738260528749531063715281 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1402912633186879271545097878102604543615525488467237149001073056060979984461940021154211331442834419874309235212097612897282052344809948030739147 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G024082P04AtanDown * q11EdgeS002G024082P04AtanP6) = N3.frac (1402912633186879271545097878102604543615525488467237149001073056060979984461940021154211331442834419874309235212097612897282052344809948030739147) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1402912633186879271545097878102604543615525488467237149001073056060979984461940021154211331442834419874309235212097612897282052344809948030739147 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (107916356398990713195776759854046503355040422189787473000082542773921537266303078550323948572525724605716095016315200992098619411139226771595319 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G024082P04AtanDown * q11EdgeS002G024082P04AtanP6) / (13 : Rat)) = N3.frac (107916356398990713195776759854046503355040422189787473000082542773921537266303078550323948572525724605716095016315200992098619411139226771595319) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt30 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : ((17330293983937874403506273925036666391488006376795890204127820082660866420307381642011222062869519846962858279754676134961408275058737 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (107916356398990713195776759854046503355040422189787473000082542773921537266303078550323948572525724605716095016315200992098619411139226771595319 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((55 * 2 ^ 520 : Nat) : Int) : Int) = (20951039858688636547539156883581645041700910859261193853591088916998419105183761423495317580184242607615824998364372620925598620297076541021614116368678917167 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G024082P04AtanDown * q11EdgeS002G024082P04AtanH0) - ((q11EdgeS002G024082P04AtanDown * q11EdgeS002G024082P04AtanP6) / (13 : Rat))) = N3.frac (20951039858688636547539156883581645041700910859261193853591088916998419105183761423495317580184242607615824998364372620925598620297076541021614116368678917167) (((55 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt35 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt37 : ((17330293983937874403506273925036666391488006376795890204127820082660866420307381642011222062869519846962858279754676134961408275058737 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (107916356398990713195776759854046503355040422189787473000082542773921537266303078550323948572525724605716095016315200992098619411139226771595319 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((55 * 2 ^ 520 : Nat) : Int) : Int) = (20951039858700507346743045862033180485284855974630248300031965539028428184888892792594610918824778241958802828071001391377393292406207389156839431313554402257 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G024082P04AtanDown * q11EdgeS002G024082P04AtanH0) + ((q11EdgeS002G024082P04AtanDown * q11EdgeS002G024082P04AtanP6) / (13 : Rat))) = N3.frac (20951039858700507346743045862033180485284855974630248300031965539028428184888892792594610918824778241958802828071001391377393292406207389156839431313554402257) (((55 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((30631843447 : Int) * 1099511627776 - (122527373787 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G024082P04AtanUp - q11EdgeS002G024082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt47 : ((20951039858700507346743045862033180485284855974630248300031965539028428184888892792594610918824778241958802828071001391377393292406207389156839431313554402257 : Int) * 1099511627776 + (1 : Int) * ((55 * 2 ^ 520 : Nat) : Int)) * (((55 * 2 ^ 520 : Nat) : Int) : Int) = (20951039858872203517010425434759168332923480121446421197878538952325681817668288238229698027931395077627294886484791872589070656665457027819200287005400361937 : Int) * ((55 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G024082P04AtanDown * q11EdgeS002G024082P04AtanH0) + ((q11EdgeS002G024082P04AtanDown * q11EdgeS002G024082P04AtanP6) / (13 : Rat))) + (q11EdgeS002G024082P04AtanUp - q11EdgeS002G024082P04AtanDown)) = N3.frac (20951039858872203517010425434759168332923480121446421197878538952325681817668288238229698027931395077627294886484791872589070656665457027819200287005400361937) (((55 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G024082P04AtanSeries.lo = N3.frac (20951039858688636547539156883581645041700910859261193853591088916998419105183761423495317580184242607615824998364372620925598620297076541021614116368678917167) (((55 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dd8c52556fa983c1
  have hBridge52 : q11EdgeS002G024082P04AtanSeries.hi = N3.frac (20951039858872203517010425434759168332923480121446421197878538952325681817668288238229698027931395077627294886484791872589070656665457027819200287005400361937) (((55 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dfbe2971f2e90fe5
  have hInt53 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt54 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt55 : (20951039858688636547539156883581645041700910859261193853591088916998419105183761423495317580184242607615824998364372620925598620297076541021614116368678917167 : Int) * ((55 * 2 ^ 520 : Nat) : Int) = (20951039858688636547539156883581645041700910859261193853591088916998419105183761423495317580184242607615824998364372620925598620297076541021614116368678917167 : Int) * ((55 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G024082P04AtanDown * q11EdgeS002G024082P04AtanH0) - ((q11EdgeS002G024082P04AtanDown * q11EdgeS002G024082P04AtanP6) / (13 : Rat))) = q11EdgeS002G024082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt58 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt59 : (20951039858872203517010425434759168332923480121446421197878538952325681817668288238229698027931395077627294886484791872589070656665457027819200287005400361937 : Int) * ((55 * 2 ^ 520 : Nat) : Int) = (20951039858872203517010425434759168332923480121446421197878538952325681817668288238229698027931395077627294886484791872589070656665457027819200287005400361937 : Int) * ((55 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G024082P04AtanDown * q11EdgeS002G024082P04AtanH0) + ((q11EdgeS002G024082P04AtanDown * q11EdgeS002G024082P04AtanP6) / (13 : Rat))) + (q11EdgeS002G024082P04AtanUp - q11EdgeS002G024082P04AtanDown)) = q11EdgeS002G024082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_5803770f8db55a7b : q11EdgeS002G024082P04AtanShifted.lo = N3.frac (20951039858688636547539156883581645041700910859261193853591088916998419105183761423495317580184242607615824998364372620925598620297076541021614116368678917167) (((55 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G024082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_616c86606da459b2 : q11EdgeS002G024082P04AtanShifted.hi = N3.frac (20951039858872203517010425434759168332923480121446421197878538952325681817668288238229698027931395077627294886484791872589070656665457027819200287005400361937) (((55 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G024082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082P04AtanShifted_exact : atanS q11EdgeS002G024082P04AtanReduced = q11EdgeS002G024082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G024082P04AtanReduced q11EdgeS002G024082P04AtanRatio q11EdgeS002G024082P04AtanIndex q11EdgeS002G024082P04AtanSeries q11EdgeS002G024082P04AtanShifted
    q11EdgeS002G024082P04AtanIndex_exact q11EdgeS002G024082P04AtanRatio_exact q11EdgeS002G024082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G024082P04AtanSeries.lo = N3.frac (20951039858688636547539156883581645041700910859261193853591088916998419105183761423495317580184242607615824998364372620925598620297076541021614116368678917167) (((55 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dd8c52556fa983c1
  have hBridge5 : q11EdgeS002G024082P04AtanSeries.hi = N3.frac (20951039858872203517010425434759168332923480121446421197878538952325681817668288238229698027931395077627294886484791872589070656665457027819200287005400361937) (((55 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dfbe2971f2e90fe5
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt8 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt9 : ((0 : Int) * ((55 * 2 ^ 520 : Nat) : Int) + (20951039858688636547539156883581645041700910859261193853591088916998419105183761423495317580184242607615824998364372620925598620297076541021614116368678917167 : Int) * 1) * (((55 * 2 ^ 520 : Nat) : Int) : Int) = (20951039858688636547539156883581645041700910859261193853591088916998419105183761423495317580184242607615824998364372620925598620297076541021614116368678917167 : Int) * 1 * ((55 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G024082P04AtanSeries.lo) = N3.frac (20951039858688636547539156883581645041700910859261193853591088916998419105183761423495317580184242607615824998364372620925598620297076541021614116368678917167) (((55 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt13 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : ((0 : Int) * ((55 * 2 ^ 520 : Nat) : Int) + (20951039858872203517010425434759168332923480121446421197878538952325681817668288238229698027931395077627294886484791872589070656665457027819200287005400361937 : Int) * 1) * (((55 * 2 ^ 520 : Nat) : Int) : Int) = (20951039858872203517010425434759168332923480121446421197878538952325681817668288238229698027931395077627294886484791872589070656665457027819200287005400361937 : Int) * 1 * ((55 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G024082P04AtanSeries.hi) = N3.frac (20951039858872203517010425434759168332923480121446421197878538952325681817668288238229698027931395077627294886484791872589070656665457027819200287005400361937) (((55 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G024082P04AtanShifted.lo = N3.frac (20951039858688636547539156883581645041700910859261193853591088916998419105183761423495317580184242607615824998364372620925598620297076541021614116368678917167) (((55 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5803770f8db55a7b
  have hBridge17 : q11EdgeS002G024082P04AtanShifted.hi = N3.frac (20951039858872203517010425434759168332923480121446421197878538952325681817668288238229698027931395077627294886484791872589070656665457027819200287005400361937) (((55 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_616c86606da459b2
  have hInt18 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt19 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt20 : (20951039858688636547539156883581645041700910859261193853591088916998419105183761423495317580184242607615824998364372620925598620297076541021614116368678917167 : Int) * ((55 * 2 ^ 520 : Nat) : Int) = (20951039858688636547539156883581645041700910859261193853591088916998419105183761423495317580184242607615824998364372620925598620297076541021614116368678917167 : Int) * ((55 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G024082P04AtanSeries.lo) = q11EdgeS002G024082P04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt24 : (20951039858872203517010425434759168332923480121446421197878538952325681817668288238229698027931395077627294886484791872589070656665457027819200287005400361937 : Int) * ((55 * 2 ^ 520 : Nat) : Int) = (20951039858872203517010425434759168332923480121446421197878538952325681817668288238229698027931395077627294886484791872589070656665457027819200287005400361937 : Int) * ((55 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G024082P04AtanSeries.hi) = q11EdgeS002G024082P04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G024082P04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_4730f2721289720a : q11EdgeS002G024082P04AtanPositive.lo = N3.frac (5256403565044789800026811338623990573791486188251607595929875193533610450874893345297115759500863542804745542154654560382376223239037722422283471006294654321625944329252403) (((1049041748046875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G024082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2291c093f2f3913a : q11EdgeS002G024082P04AtanPositive.hi = N3.frac (5256403565048291062127320566938304121441491159222885193579678305355680900823705172773090655654586881450267122635446973196952377550879860803815957807188103786313843516150221) (((1049041748046875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G024082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082P04AtanPositive_exact : atanP q11EdgeS002G024082P04AtanMagnitude = q11EdgeS002G024082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G024082P04AtanMagnitude q11EdgeS002G024082P04AtanReduced q11EdgeS002G024082P04AtanShifted q11EdgeS002G024082P04AtanPositive
    q11EdgeS002G024082P04AtanReduced_exact q11EdgeS002G024082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G024082P04AtanMagnitude = N3.frac (82529608296534265451) (9196934265000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (9196934265000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9196934264999999999 rfl
  have hInt7 : (1 : Int) * 9196934265000000000 < (82529608296534265451 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73332674031534265450 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G024082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G024082P04AtanShifted.lo = N3.frac (20951039858688636547539156883581645041700910859261193853591088916998419105183761423495317580184242607615824998364372620925598620297076541021614116368678917167) (((55 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5803770f8db55a7b
  have hBridge24 : q11EdgeS002G024082P04AtanShifted.hi = N3.frac (20951039858872203517010425434759168332923480121446421197878538952325681817668288238229698027931395077627294886484791872589070656665457027819200287005400361937) (((55 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_616c86606da459b2
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (((1049041748046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1049041748046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1049041748046874)
  have hInt33 : ((157079632679489661923 : Int) * ((55 * 2 ^ 520 : Nat) : Int) - (20951039858872203517010425434759168332923480121446421197878538952325681817668288238229698027931395077627294886484791872589070656665457027819200287005400361937 : Int) * 100000000000000000000) * (((1049041748046875 * 2 ^ 520 : Nat) : Int) : Int) = (5256403565044789800026811338623990573791486188251607595929875193533610450874893345297115759500863542804745542154654560382376223239037722422283471006294654321625944329252403 : Int) * 100000000000000000000 * ((55 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G024082P04AtanShifted.hi) = N3.frac (5256403565044789800026811338623990573791486188251607595929875193533610450874893345297115759500863542804745542154654560382376223239037722422283471006294654321625944329252403) (((1049041748046875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt42 : (((1049041748046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1049041748046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1049041748046874)
  have hInt43 : ((314159265358979323847 : Int) * ((55 * 2 ^ 520 : Nat) : Int) - (20951039858688636547539156883581645041700910859261193853591088916998419105183761423495317580184242607615824998364372620925598620297076541021614116368678917167 : Int) * 200000000000000000000) * (((1049041748046875 * 2 ^ 520 : Nat) : Int) : Int) = (5256403565048291062127320566938304121441491159222885193579678305355680900823705172773090655654586881450267122635446973196952377550879860803815957807188103786313843516150221 : Int) * 200000000000000000000 * ((55 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G024082P04AtanShifted.lo) = N3.frac (5256403565048291062127320566938304121441491159222885193579678305355680900823705172773090655654586881450267122635446973196952377550879860803815957807188103786313843516150221) (((1049041748046875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G024082P04AtanPositive.lo = N3.frac (5256403565044789800026811338623990573791486188251607595929875193533610450874893345297115759500863542804745542154654560382376223239037722422283471006294654321625944329252403) (((1049041748046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4730f2721289720a
  have hBridge46 : q11EdgeS002G024082P04AtanPositive.hi = N3.frac (5256403565048291062127320566938304121441491159222885193579678305355680900823705172773090655654586881450267122635446973196952377550879860803815957807188103786313843516150221) (((1049041748046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2291c093f2f3913a
  have hInt47 : (((1049041748046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1049041748046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1049041748046874)
  have hInt48 : (((1049041748046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1049041748046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1049041748046874)
  have hInt49 : (5256403565044789800026811338623990573791486188251607595929875193533610450874893345297115759500863542804745542154654560382376223239037722422283471006294654321625944329252403 : Int) * ((1049041748046875 * 2 ^ 520 : Nat) : Int) = (5256403565044789800026811338623990573791486188251607595929875193533610450874893345297115759500863542804745542154654560382376223239037722422283471006294654321625944329252403 : Int) * ((1049041748046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G024082P04AtanShifted.hi) = q11EdgeS002G024082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((1049041748046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1049041748046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1049041748046874)
  have hInt52 : (((1049041748046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1049041748046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1049041748046874)
  have hInt53 : (5256403565048291062127320566938304121441491159222885193579678305355680900823705172773090655654586881450267122635446973196952377550879860803815957807188103786313843516150221 : Int) * ((1049041748046875 * 2 ^ 520 : Nat) : Int) = (5256403565048291062127320566938304121441491159222885193579678305355680900823705172773090655654586881450267122635446973196952377550879860803815957807188103786313843516150221 : Int) * ((1049041748046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G024082P04AtanShifted.lo) = q11EdgeS002G024082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G024082P04AtanValue_exact : atanI q11EdgeS002G024082P04AtanArgument = q11EdgeS002G024082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G024082P04AtanArgument q11EdgeS002G024082P04AtanMagnitude q11EdgeS002G024082P04AtanPositive q11EdgeS002G024082P04AtanValue
    q11EdgeS002G024082P04AtanMagnitude_exact q11EdgeS002G024082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G024082P04AtanArgument = N3.frac (82529608296534265451) (9196934265000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (9196934265000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9196934264999999999 rfl
  have hInt7 : (0 : Int) * 9196934265000000000 ≤ (82529608296534265451 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 82529608296534265451 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G024082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G024082P04AtanPositive.lo = N3.frac (5256403565044789800026811338623990573791486188251607595929875193533610450874893345297115759500863542804745542154654560382376223239037722422283471006294654321625944329252403) (((1049041748046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4730f2721289720a
  have hBridge10 : q11EdgeS002G024082P04AtanPositive.hi = N3.frac (5256403565048291062127320566938304121441491159222885193579678305355680900823705172773090655654586881450267122635446973196952377550879860803815957807188103786313843516150221) (((1049041748046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2291c093f2f3913a
  have hInt11 : 0 < ((1049041748046875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1049041748046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1049041748046874)
  have hInt12 : (1605084905515 : Int) * ((1049041748046875 * 2 ^ 520 : Nat) : Int) ≤ (5256403565044789800026811338623990573791486188251607595929875193533610450874893345297115759500863542804745542154654560382376223239037722422283471006294654321625944329252403 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2432312375769267403389087266419921442776815275969846035685256164844430325969699292032890492675692101451814559360374187627556820270050092777923669868671088449466115689545728 rfl
  have hInt13 : (5256403565044789800026811338623990573791486188251607595929875193533610450874893345297115759500863542804745542154654560382376223239037722422283471006294654321625944329252403 : Int) * 1099511627776 < ((1605084905515 : Int)+1) * ((1049041748046875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1168417292916488653625421400090437624661490974677525232746364340061316850075442718338706608882802471414160793179941890482582161930423839580737710479642511550533884310454271 rfl
  have hBridge14 : (rdn q11EdgeS002G024082P04AtanPositive.lo) = N3.frac (1605084905515) 1099511627776 := root129_rdn_cert (1605084905515 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((1049041748046875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1049041748046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1049041748046874)
  have hInt16 : ((1605084905517 : Int)-1) * ((1049041748046875 * 2 ^ 520 : Nat) : Int) < (5256403565048291062127320566938304121441491159222885193579678305355680900823705172773090655654586881450267122635446973196952377550879860803815957807188103786313843516150221 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2681261098484829888755095936615867542459568159620286252648465365705511455154996884154202988415917535558093722925247196445128523097006860294853721574945355245272836652138495 rfl
  have hInt17 : (5256403565048291062127320566938304121441491159222885193579678305355680900823705172773090655654586881450267122635446973196952377550879860803815957807188103786313843516150221 : Int) * 1099511627776 ≤ (1605084905517 : Int) * ((1049041748046875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 919468570200926168259412729894491524978738091027085015783155139200235720890145126217394113142577037307881629615068881665010459103467072063807658773368244754727163347861504 rfl
  have hBridge18 : (rup q11EdgeS002G024082P04AtanPositive.hi) = N3.frac (1605084905517) 1099511627776 := root129_rup_cert (1605084905517 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G024082P04AtanValue.lo = N3.frac (1605084905515) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G024082P04AtanValue.hi = N3.frac (1605084905517) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1605084905515 : Int) * 1099511627776 = (1605084905515 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G024082P04AtanPositive.lo) = q11EdgeS002G024082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1605084905517 : Int) * 1099511627776 = (1605084905517 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G024082P04AtanPositive.hi) = q11EdgeS002G024082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G024082P04 : EV := ⟨⟨((-606684926545 : Rat) / 1099511627776), ((-606684924975 : Rat) / 1099511627776)⟩, ⟨((1101433783179 : Rat) / 2199023255552), ((275358446273 : Rat) / 549755813888)⟩, ⟨((1605084905515 : Rat) / 1099511627776), ((1605084905517 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G024082P04AtU_exact : edge q11EdgeS002G024082P04U q11EdgeS002G024082Y = q11EdgeS002G024082P04 := by
  refine q11Edge082_exact q11EdgeS002G024082P04U q11EdgeS002G024082Y q11EdgeS002G024082P04LogArgument q11EdgeS002G024082P04AtanArgument q11EdgeS002G024082P04LogValue q11EdgeS002G024082P04AtanValue q11EdgeS002G024082P04
    q11EdgeS002G024082P04LogArgument_exact q11EdgeS002G024082P04AtanArgument_exact q11EdgeS002G024082P04LogValue_exact q11EdgeS002G024082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G024082P04U = N3.frac (82529608296534265451) (50322585762570245000) := rfl
  have hBridge5 : q11EdgeS002G024082Y = N3.frac (1839386853000000) (10064517152514049) := rfl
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
  have hInt17 : 0 < (50322585762570245000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50322585762570244999 rfl
  have hInt18 : (0 : Int) * 50322585762570245000 ≤ (82529608296534265451 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 82529608296534265451 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G024082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (10064517152514049 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10064517152514048 rfl
  have hInt22 : (0 : Int) * 10064517152514049 ≤ (1839386853000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1839386853000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G024082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G024082P04LogValue.lo = N3.frac (1101433783179) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G024082P04LogValue.hi = N3.frac (275358446273) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1101433783179 : Int) * (2199023255552 : Int) = (1101433783179 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082P04LogValue.lo) = N3.frac (1101433783179) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (275358446273 : Int) * (549755813888 : Int) = (275358446273 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082P04LogValue.hi) = N3.frac (275358446273) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G024082P04AtanValue.lo = N3.frac (1605084905515) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G024082P04AtanValue.hi = N3.frac (1605084905517) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1101433783179 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1097589472373 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082P04LogValue.lo) - (1 : Rat)) = N3.frac (-1097589472373) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (50322585762570245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (110660536371401944666986250240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (82529608296534265451 : Int) * (-1097589472373 : Int) * (110660536371401944666986250240000 : Int) = (-90583629225343407740878212885223 : Int) * 50322585762570245000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G024082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082P04LogValue.lo) - (1 : Rat))) = N3.frac (-90583629225343407740878212885223) (110660536371401944666986250240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (10064517152514049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (172907088080315538542166016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1839386853000000 : Int) * (1605084905515 : Int) * (172907088080315538542166016 : Int) = (46130813643016221785859375 : Int) * 10064517152514049 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G024082Y * q11EdgeS002G024082P04AtanValue.lo) = N3.frac (46130813643016221785859375) (172907088080315538542166016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (110660536371401944666986250240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (172907088080315538542166016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (110660536371401944666986250240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-90583629225343407740878212885223 : Int) * 172907088080315538542166016 + (46130813643016221785859375 : Int) * 110660536371401944666986250240000) * (110660536371401944666986250240000 : Int) = (-61059908493813025797928212885223 : Int) * 110660536371401944666986250240000 * 172907088080315538542166016 := rfl
  have hBridge57 : ((q11EdgeS002G024082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G024082Y * q11EdgeS002G024082P04AtanValue.lo)) = N3.frac (-61059908493813025797928212885223) (110660536371401944666986250240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((275358446273 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-274397367615 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082P04LogValue.hi) - (1 : Rat)) = N3.frac (-274397367615) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (50322585762570245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5533026818570097233349312512000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (82529608296534265451 : Int) * (-274397367615 : Int) * (5533026818570097233349312512000 : Int) = (-4529181453373213353480408153873 : Int) * 50322585762570245000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS002G024082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082P04LogValue.hi) - (1 : Rat))) = N3.frac (-4529181453373213353480408153873) (5533026818570097233349312512000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (10064517152514049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (172907088080315538542166016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1839386853000000 : Int) * (1605084905517 : Int) * (172907088080315538542166016 : Int) = (46130813643073702625015625 : Int) * 10064517152514049 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G024082Y * q11EdgeS002G024082P04AtanValue.hi) = N3.frac (46130813643073702625015625) (172907088080315538542166016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5533026818570097233349312512000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (172907088080315538542166016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5533026818570097233349312512000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-4529181453373213353480408153873 : Int) * 172907088080315538542166016 + (46130813643073702625015625 : Int) * 5533026818570097233349312512000) * (5533026818570097233349312512000 : Int) = (-3052995416794854869479908153873 : Int) * 5533026818570097233349312512000 * 172907088080315538542166016 := rfl
  have hBridge77 : ((q11EdgeS002G024082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G024082Y * q11EdgeS002G024082P04AtanValue.hi)) = N3.frac (-3052995416794854869479908153873) (5533026818570097233349312512000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (110660536371401944666986250240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-606684926545 : Int) * 110660536371401944666986250240000 ≤ (-61059908493813025797928212885223 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28321218888777115553190434045952 rfl
  have hInt80 : (-61059908493813025797928212885223 : Int) * 1099511627776 < ((-606684926545 : Int)+1) * 110660536371401944666986250240000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82339317482624829113795816194047 rfl
  have hBridge81 : (rdn ((q11EdgeS002G024082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G024082Y * q11EdgeS002G024082P04AtanValue.lo))) = N3.frac (-606684926545) 1099511627776 := root129_rdn_cert (-606684926545 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5533026818570097233349312512000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-606684924975 : Int)-1) * 5533026818570097233349312512000 < (-3052995416794854869479908153873 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1616957408018989752020790935551 rfl
  have hInt84 : (-3052995416794854869479908153873 : Int) * 1099511627776 ≤ (-606684924975 : Int) * 5533026818570097233349312512000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3916069410551107481328521576448 rfl
  have hBridge85 : (rup ((q11EdgeS002G024082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G024082Y * q11EdgeS002G024082P04AtanValue.hi))) = N3.frac (-606684924975) 1099511627776 := root129_rup_cert (-606684924975 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G024082P04.g.lo = N3.frac (-606684926545) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-606684926545 : Int) * 1099511627776 = (-606684926545 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G024082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G024082Y * q11EdgeS002G024082P04AtanValue.lo))) = q11EdgeS002G024082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G024082P04.g.hi = N3.frac (-606684924975) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-606684924975 : Int) * 1099511627776 = (-606684924975 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G024082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G024082Y * q11EdgeS002G024082P04AtanValue.hi))) = q11EdgeS002G024082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G024082P04.l.lo = N3.frac (1101433783179) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1101433783179 : Int) * 2199023255552 = (1101433783179 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082P04LogValue.lo) = q11EdgeS002G024082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G024082P04.l.hi = N3.frac (275358446273) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (275358446273 : Int) * 549755813888 = (275358446273 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082P04LogValue.hi) = q11EdgeS002G024082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G024082P04.a.lo = N3.frac (1605084905515) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1605084905515 : Int) * 1099511627776 = (1605084905515 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G024082P04AtanValue.lo = q11EdgeS002G024082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G024082P04.a.hi = N3.frac (1605084905517) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1605084905517 : Int) * 1099511627776 = (1605084905517 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G024082P04AtanValue.hi = q11EdgeS002G024082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G024082P04_exact : edge (q11EdgeS002G024082X - pinnedEdge 4) q11EdgeS002G024082Y = q11EdgeS002G024082P04 := by
  rw [q11EdgeS002G024082P04U_exact]
  exact q11EdgeS002G024082P04AtU_exact

end Li2Lean.P0.Q11Data
end
