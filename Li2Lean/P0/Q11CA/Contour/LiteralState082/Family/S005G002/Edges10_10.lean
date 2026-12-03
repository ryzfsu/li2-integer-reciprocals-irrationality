/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G002.Coordinates
-- ROOT-158 N3 literal encoding shape=LiteralState082 generator_sha256=ffe575e50e7a4914aee3ed00f793399555b3f61f230d20872b76ae9719eaf364
import Li2Lean.P0.Q11CA.Contour.LiteralState082.DyadicCertificate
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
private theorem root129_rdn_floor (x : Rat) :
    rdn x = (((⌊x * (1099511627776 : Rat)⌋ : Int) : Rat) / 1099511627776) := by
  have hx : x * (1099511627776 : Rat) =
      ((x.num * (1099511627776 : Int) : Int) : Rat) / (x.den : Rat) := by
    rw [Int.cast_mul]
    calc
      x * (1099511627776 : Rat) = ((x.num : Rat) / x.den) * 1099511627776 :=
        (congrArg (fun r : Rat => r * (1099511627776 : Rat)) (Rat.num_div_den x)).symm
      _ = _ := by push_cast <;> ring
  change ((x.num * 1099511627776 / (x.den : Int) : Int) : Rat) / 1099511627776 = _
  rw [hx, Rat.floor_intCast_div_natCast]

private theorem root129_rdn_cert {x : Rat} {a : Int} {b : Nat} (m : Int)
    (hd : 0 < b) (h : x = N3.frac a b)
    (hl : m * (b : Int) ≤ a * 1099511627776)
    (hu : a * 1099511627776 < (m + 1) * (b : Int)) :
    rdn x = N3.frac m 1099511627776 := by
  rw [root129_rdn_floor, N3.floor_mul m hd h hl hu]
  rfl

private theorem root129_rup_cert {x : Rat} {a : Int} {b : Nat} (m : Int)
    (hd : 0 < b) (h : x = N3.frac a b)
    (hl : (m - 1) * (b : Int) < a * 1099511627776)
    (hu : a * 1099511627776 ≤ m * (b : Int)) :
    rup x = N3.frac m 1099511627776 := by
  have hn : -x = N3.frac (-a) b := (congrArg (fun u : Rat => -u) h).trans (N3.neg a b)
  have hnlo : (-m) * (b : Int) ≤ (-a) * 1099511627776 := by nlinarith only [hu]
  have hnhi : (-a) * 1099511627776 < (-m + 1) * (b : Int) := by nlinarith only [hl]
  rw [rup, root129_rdn_cert (-m) hd hn hnlo hnhi, N3.neg, neg_neg]

private theorem root129_pow2z_nonneg (k : Int) (h : 0 ≤ k) :
    pow2z k = (2 : Rat) ^ k.toNat := by rw [pow2z, if_pos h]

private theorem root129_pow2z_neg (k : Int) (h : k < 0) :
    pow2z k = 1 / (2 : Rat) ^ (-k).toNat := by rw [pow2z, if_neg (not_le_of_gt h)]

private theorem root129_logRed_upper (q : Rat) (k : Int)
    (hk : (Nat.log2 q.num.natAbs : Int) - (Nat.log2 q.den : Int) = k)
    (hu : (4 : Rat) / 3 < q / pow2z k) : logRed q = k + 1 := by
  unfold logRed
  dsimp only
  rw [hk, if_pos hu]

private theorem root129_logRed_lower (q : Rat) (k : Int)
    (hk : (Nat.log2 q.num.natAbs : Int) - (Nat.log2 q.den : Int) = k)
    (hu : q / pow2z k ≤ (4 : Rat) / 3) (hl : q / pow2z k < (2 : Rat) / 3) :
    logRed q = k - 1 := by
  unfold logRed
  dsimp only
  rw [hk, if_neg (not_lt_of_ge hu), if_pos hl]

private theorem root129_logRed_middle (q : Rat) (k : Int)
    (hk : (Nat.log2 q.num.natAbs : Int) - (Nat.log2 q.den : Int) = k)
    (hu : q / pow2z k ≤ (4 : Rat) / 3) (hl : (2 : Rat) / 3 ≤ q / pow2z k) :
    logRed q = k := by
  unfold logRed
  dsimp only
  rw [hk, if_neg (not_lt_of_ge hu), if_neg (not_lt_of_ge hl)]

private theorem root129_logRed_zero : logRed (0 : Rat) = -1 := by
  change logRed (0 : Rat) = (0 : Int) - 1
  apply root129_logRed_lower
  · rfl
  · simpa only [zero_div, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat] using
      (N3.le (a := 0) (b := 1) (c := 4) (d := 3)
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
  · simpa only [zero_div, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat] using
      (N3.lt (a := 0) (b := 1) (c := 2) (d := 3)
        (by decide +kernel) (by decide +kernel) (by decide +kernel))

def q11EdgeS005G002082F01U : Rat := ((1464933002898847729229 : Rat) / 493403098902687605000)
def q11EdgeS005G002082F01LogArgument : Rat := ((2442489309530855431129977721256129700934441 : Rat) / 243446618006775326481245492220636025000000)
def q11EdgeS005G002082F01AtanArgument : Rat := ((1464933002898847729229 : Rat) / 544481961637500000000)
theorem q11EdgeS005G002082F01U_exact : q11EdgeS005G002082X + frequencyEdge 1 = q11EdgeS005G002082F01U := by
  have hBridge1 : q11EdgeS005G002082X = N3.frac (724828354544816321729) (493403098902687605000) := by simp only [q11EdgeS005G002082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (493403098902687605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (493403098902687605000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((724828354544816321729 : Int) * 2 + (3 : Int) * 493403098902687605000) * (493403098902687605000 : Int) = (1464933002898847729229 : Int) * 493403098902687605000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G002082X + frequencyEdge 1) = N3.frac (1464933002898847729229) (493403098902687605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G002082F01U = N3.frac (1464933002898847729229) (493403098902687605000) := by simp only [q11EdgeS005G002082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (493403098902687605000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (493403098902687605000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1464933002898847729229 : Int) * 493403098902687605000 = (1464933002898847729229 : Int) * 493403098902687605000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G002082X + frequencyEdge 1) = q11EdgeS005G002082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G002082F01LogArgument_exact : q11EdgeS005G002082F01U ^ 2 + q11EdgeS005G002082Y ^ 2 = q11EdgeS005G002082F01LogArgument := by
  have hBridge1 : q11EdgeS005G002082F01U = N3.frac (1464933002898847729229) (493403098902687605000) := by simp only [q11EdgeS005G002082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (493403098902687605000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (493403098902687605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (243446618006775326481245492220636025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1464933002898847729229 : Int) * (1464933002898847729229 : Int) * (243446618006775326481245492220636025000000 : Int) = (2146028702982235409448571471256129700934441 : Int) * 493403098902687605000 * 493403098902687605000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G002082F01U * q11EdgeS005G002082F01U) = N3.frac (2146028702982235409448571471256129700934441) (243446618006775326481245492220636025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082F01U ^ 2) = (q11EdgeS005G002082F01U * q11EdgeS005G002082F01U) := pow_two q11EdgeS005G002082F01U
  have hBridge8 : (q11EdgeS005G002082F01U ^ 2) = N3.frac (2146028702982235409448571471256129700934441) (243446618006775326481245492220636025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082Y = N3.frac (108896392327500000) (98680619780537521) := by simp only [q11EdgeS005G002082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (98680619780537521 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (98680619780537521 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (9737864720271013059249819688825441 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (108896392327500000 : Int) * (108896392327500000 : Int) * (9737864720271013059249819688825441 : Int) = (11858424261944800867256250000000000 : Int) * 98680619780537521 * 98680619780537521 := by decide +kernel
  have hBridge14 : (q11EdgeS005G002082Y * q11EdgeS005G002082Y) = N3.frac (11858424261944800867256250000000000) (9737864720271013059249819688825441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G002082Y ^ 2) = (q11EdgeS005G002082Y * q11EdgeS005G002082Y) := pow_two q11EdgeS005G002082Y
  have hBridge16 : (q11EdgeS005G002082Y ^ 2) = N3.frac (11858424261944800867256250000000000) (9737864720271013059249819688825441) := hBridge15.trans hBridge14
  have hInt17 : (243446618006775326481245492220636025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (9737864720271013059249819688825441 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (243446618006775326481245492220636025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((2146028702982235409448571471256129700934441 : Int) * 9737864720271013059249819688825441 + (11858424261944800867256250000000000 : Int) * 243446618006775326481245492220636025000000) * (243446618006775326481245492220636025000000 : Int) = (2442489309530855431129977721256129700934441 : Int) * 243446618006775326481245492220636025000000 * 9737864720271013059249819688825441 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G002082F01U ^ 2) + (q11EdgeS005G002082Y ^ 2)) = N3.frac (2442489309530855431129977721256129700934441) (243446618006775326481245492220636025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G002082F01LogArgument = N3.frac (2442489309530855431129977721256129700934441) (243446618006775326481245492220636025000000) := by simp only [q11EdgeS005G002082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (243446618006775326481245492220636025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (243446618006775326481245492220636025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2442489309530855431129977721256129700934441 : Int) * 243446618006775326481245492220636025000000 = (2442489309530855431129977721256129700934441 : Int) * 243446618006775326481245492220636025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G002082F01U ^ 2) + (q11EdgeS005G002082Y ^ 2)) = q11EdgeS005G002082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G002082F01AtanArgument_exact : q11EdgeS005G002082F01U / q11EdgeS005G002082Y = q11EdgeS005G002082F01AtanArgument := by
  have hBridge1 : q11EdgeS005G002082F01U = N3.frac (1464933002898847729229) (493403098902687605000) := by simp only [q11EdgeS005G002082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G002082Y = N3.frac (108896392327500000) (98680619780537521) := by simp only [q11EdgeS005G002082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (493403098902687605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (98680619780537521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (544481961637500000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (108896392327500000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1464933002898847729229 : Int) * 98680619780537521 * (544481961637500000000 : Int) = (1464933002898847729229 : Int) * 493403098902687605000 * (108896392327500000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G002082F01U / q11EdgeS005G002082Y) = N3.frac (1464933002898847729229) (544481961637500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G002082F01AtanArgument = N3.frac (1464933002898847729229) (544481961637500000000) := by simp only [q11EdgeS005G002082F01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (544481961637500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (544481961637500000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1464933002898847729229 : Int) * 544481961637500000000 = (1464933002898847729229 : Int) * 544481961637500000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G002082F01U / q11EdgeS005G002082Y) = q11EdgeS005G002082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G002082F01LogK : Int := 3
def q11EdgeS005G002082F01LogDown : Rat := ((1378919030861 : Rat) / 1099511627776)
def q11EdgeS005G002082F01LogUp : Rat := ((689459515431 : Rat) / 549755813888)
def q11EdgeS005G002082F01LogY : Rat := ((279407403085 : Rat) / 2478430658637)
theorem q11EdgeS005G002082F01LogK_exact : logRed q11EdgeS005G002082F01LogArgument = q11EdgeS005G002082F01LogK := by
  have hBridge1 : q11EdgeS005G002082F01LogArgument = N3.frac (2442489309530855431129977721256129700934441) (243446618006775326481245492220636025000000) := by simp only [q11EdgeS005G002082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (243446618006775326481245492220636025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (86630891133549315835351943005548603355161 : Int) * 2442489309530855431129977721256129700934441 + (-869163955536801520280283542821489016270780 : Int) * 243446618006775326481245492220636025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G002082F01LogArgument.num = (2442489309530855431129977721256129700934441 : Int) ∧ q11EdgeS005G002082F01LogArgument.den = (243446618006775326481245492220636025000000 : Nat) := N3.canonical hInt2 (86630891133549315835351943005548603355161) (-869163955536801520280283542821489016270780) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 2442489309530855431129977721256129700934441 := by decide +kernel
  have hInt6 : (2442489309530855431129977721256129700934441 : Nat) < 2 ^ (140 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 2442489309530855431129977721256129700934441 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 137 ≤ 243446618006775326481245492220636025000000 := by decide +kernel
  have hInt9 : (243446618006775326481245492220636025000000 : Nat) < 2 ^ (137 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 243446618006775326481245492220636025000000 = 137 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (243446618006775326481245492220636025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1947572944054202611849963937765088200000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2442489309530855431129977721256129700934441 : Int) * 1 * (1947572944054202611849963937765088200000000 : Int) = (2442489309530855431129977721256129700934441 : Int) * 243446618006775326481245492220636025000000 * (8 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G002082F01LogArgument / pow2z (3 : Int)) = N3.frac (2442489309530855431129977721256129700934441) (1947572944054202611849963937765088200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
  have hBridge23 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge24 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge30 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge23 hBridge24).trans (N3.div hInt25 hInt28 hInt26 hInt27 hInt29)
  have hBridge31 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge32 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt33 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge38 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge32).trans (N3.div hInt33 hInt36 hInt34 hInt35 hInt37)
  have hInt39 : 0 < (1947572944054202611849963937765088200000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (2442489309530855431129977721256129700934441 : Int) * 3 ≤ (4 : Int) * 1947572944054202611849963937765088200000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G002082F01LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (1947572944054202611849963937765088200000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 1947572944054202611849963937765088200000000 ≤ (2442489309530855431129977721256129700934441 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G002082F01LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (140 : Int) - 137 = 3 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G002082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G002082F01LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2442489309530855431129977721256129700934441 : Int) - (Nat.log2 243446618006775326481245492220636025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G002082F01LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS005G002082F01LogDown_exact : rdn (q11EdgeS005G002082F01LogArgument / pow2z q11EdgeS005G002082F01LogK) = q11EdgeS005G002082F01LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G002082F01LogK = pow2z (3 : Int) := by simp only [q11EdgeS005G002082F01LogK]
  have hBridge8 : pow2z q11EdgeS005G002082F01LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082F01LogArgument = N3.frac (2442489309530855431129977721256129700934441) (243446618006775326481245492220636025000000) := by simp only [q11EdgeS005G002082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (243446618006775326481245492220636025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1947572944054202611849963937765088200000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2442489309530855431129977721256129700934441 : Int) * 1 * (1947572944054202611849963937765088200000000 : Int) = (2442489309530855431129977721256129700934441 : Int) * 243446618006775326481245492220636025000000 * (8 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G002082F01LogArgument / pow2z q11EdgeS005G002082F01LogK) = N3.frac (2442489309530855431129977721256129700934441) (1947572944054202611849963937765088200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1947572944054202611849963937765088200000000 : Nat) := by decide +kernel
  have hInt17 : (1378919030861 : Int) * 1947572944054202611849963937765088200000000 ≤ (2442489309530855431129977721256129700934441 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (2442489309530855431129977721256129700934441 : Int) * 1099511627776 < ((1378919030861 : Int)+1) * 1947572944054202611849963937765088200000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G002082F01LogArgument / pow2z q11EdgeS005G002082F01LogK)) = N3.frac (1378919030861) 1099511627776 := root129_rdn_cert (1378919030861 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G002082F01LogDown = N3.frac (1378919030861) (1099511627776) := by simp only [q11EdgeS005G002082F01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1378919030861 : Int) * 1099511627776 = (1378919030861 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G002082F01LogArgument / pow2z q11EdgeS005G002082F01LogK)) = q11EdgeS005G002082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G002082F01LogUp_exact : rup (q11EdgeS005G002082F01LogArgument / pow2z q11EdgeS005G002082F01LogK) = q11EdgeS005G002082F01LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G002082F01LogK = pow2z (3 : Int) := by simp only [q11EdgeS005G002082F01LogK]
  have hBridge8 : pow2z q11EdgeS005G002082F01LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082F01LogArgument = N3.frac (2442489309530855431129977721256129700934441) (243446618006775326481245492220636025000000) := by simp only [q11EdgeS005G002082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (243446618006775326481245492220636025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1947572944054202611849963937765088200000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2442489309530855431129977721256129700934441 : Int) * 1 * (1947572944054202611849963937765088200000000 : Int) = (2442489309530855431129977721256129700934441 : Int) * 243446618006775326481245492220636025000000 * (8 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G002082F01LogArgument / pow2z q11EdgeS005G002082F01LogK) = N3.frac (2442489309530855431129977721256129700934441) (1947572944054202611849963937765088200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1947572944054202611849963937765088200000000 : Nat) := by decide +kernel
  have hInt17 : ((1378919030862 : Int)-1) * 1947572944054202611849963937765088200000000 < (2442489309530855431129977721256129700934441 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (2442489309530855431129977721256129700934441 : Int) * 1099511627776 ≤ (1378919030862 : Int) * 1947572944054202611849963937765088200000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G002082F01LogArgument / pow2z q11EdgeS005G002082F01LogK)) = N3.frac (1378919030862) 1099511627776 := root129_rup_cert (1378919030862 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G002082F01LogUp = N3.frac (689459515431) (549755813888) := by simp only [q11EdgeS005G002082F01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1378919030862 : Int) * 549755813888 = (689459515431 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G002082F01LogArgument / pow2z q11EdgeS005G002082F01LogK)) = q11EdgeS005G002082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G002082F01LogY_exact : logCoordinate q11EdgeS005G002082F01LogDown = q11EdgeS005G002082F01LogY := by
  have hBridge1 : q11EdgeS005G002082F01LogDown = N3.frac (1378919030861) (1099511627776) := by simp only [q11EdgeS005G002082F01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1378919030861 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (279407403085 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G002082F01LogDown - (1 : Rat)) = N3.frac (279407403085) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1378919030861 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2478430658637 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G002082F01LogDown + (1 : Rat)) = N3.frac (2478430658637) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2478430658637 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2478430658637 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (279407403085 : Int) * 1099511627776 * (2478430658637 : Int) = (279407403085 : Int) * 1099511627776 * (2478430658637 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G002082F01LogDown - (1 : Rat)) / (q11EdgeS005G002082F01LogDown + (1 : Rat))) = N3.frac (279407403085) (2478430658637) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G002082F01LogDown = ((q11EdgeS005G002082F01LogDown - (1 : Rat)) / (q11EdgeS005G002082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G002082F01LogDown = N3.frac (279407403085) (2478430658637) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G002082F01LogY = N3.frac (279407403085) (2478430658637) := by simp only [q11EdgeS005G002082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2478430658637 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2478430658637 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (279407403085 : Int) * 2478430658637 = (279407403085 : Int) * 2478430658637 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G002082F01LogDown = q11EdgeS005G002082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G002082F01LogH0 : Rat := ((676251945393347503161327011459358712687963173260821063775239665800715514639810679610353214932779916412862691478920485707201148 : Rat) / 673377270122864665667688866917642703310530586083835063987430743705867705201894639607533347277770062356336421871188273293968373)
def q11EdgeS005G002082F01LogH1 : Rat := ((36822474937782126864494042281045620660040796439866787132808278623357806923549611569071362607355069999 : Rat) / 109623813829578558497624281541412597569281160932656474085330507141533776051919006212732189005718772717)
def q11EdgeS005G002082F01LogH2 : Rat := ((18010059910645602794682505858916755995464738526876840547424369137639072700768 : Rat) / 89232151809559918168375564498932082707616304125039310482186564240902148929465)
def q11EdgeS005G002082F01LogH3 : Rat := ((419194823094733466903311347989403183691928817029671 : Rat) / 2905345704882217455306785419336932387992244853456797)
def q11EdgeS005G002082F01LogH4 : Rat := ((7585713366497611428592276 : Rat) / 67568803826390169849675459)
def q11EdgeS005G002082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G002082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G002082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G002082F01LogP1 : Rat := ((78068496898703667517225 : Rat) / 6142618529671833622697769)
def q11EdgeS005G002082F01LogP2 : Rat := ((6094690208022904153175901696110897595671700625 : Rat) / 37731762401067759159828382069310810233665517577361)
def q11EdgeS005G002082F01LogP3 : Rat := ((475803303603595703122099194152585975456894840218609688734987230765625 : Rat) / 231771822881973813424352115581641773266535854870231975278406660365979607609)
def q11EdgeS005G002082F01LogP4 : Rat := ((37145248731770270700167924937948063684614422377481844104104638325009283993196175479625390625 : Rat) / 1423685893890630629839276383654709059341313778346187975134162430409529559115831249516002454619724321)
def q11EdgeS005G002082F01LogP5 : Rat := ((2899873735417783717156469802459948578379093559861451947518402677131649018525802544029165756801964203444164541015625 : Rat) / 8745159352244995658021933336592762380656241377712143688148451216959320846777852462435498016594416394238135348976471081739849)
def q11EdgeS005G002082F01LogP6 : Rat := ((226388783720095467808532190570338693103170453659744723754730173004460952352221381190837594812179556632964626693520794138522096523681640625 : Rat) / 53718177882033040165178105562117283130981146557753722042413818605224960516589351490941926581230606529912136919691008186748116049005625065637610696881)
theorem q11EdgeS005G002082F01LogH6_exact : hsum (q11EdgeS005G002082F01LogY ^ 2) 6 0 = q11EdgeS005G002082F01LogH6 := by
  have hBridge1 : q11EdgeS005G002082F01LogY = N3.frac (279407403085) (2478430658637) := by simp only [q11EdgeS005G002082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2478430658637 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2478430658637 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6142618529671833622697769 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (279407403085 : Int) * (279407403085 : Int) * (6142618529671833622697769 : Int) = (78068496898703667517225 : Int) * 2478430658637 * 2478430658637 := by decide +kernel
  have hBridge6 : (q11EdgeS005G002082F01LogY * q11EdgeS005G002082F01LogY) = N3.frac (78068496898703667517225) (6142618529671833622697769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082F01LogY ^ 2) = (q11EdgeS005G002082F01LogY * q11EdgeS005G002082F01LogY) := pow_two q11EdgeS005G002082F01LogY
  have hBridge8 : (q11EdgeS005G002082F01LogY ^ 2) = N3.frac (78068496898703667517225) (6142618529671833622697769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082F01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G002082F01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G002082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G002082F01LogH5_exact : hsum (q11EdgeS005G002082F01LogY ^ 2) 5 1 = q11EdgeS005G002082F01LogH5 := by
  have hBridge1 : q11EdgeS005G002082F01LogY = N3.frac (279407403085) (2478430658637) := by simp only [q11EdgeS005G002082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2478430658637 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2478430658637 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6142618529671833622697769 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (279407403085 : Int) * (279407403085 : Int) * (6142618529671833622697769 : Int) = (78068496898703667517225 : Int) * 2478430658637 * 2478430658637 := by decide +kernel
  have hBridge6 : (q11EdgeS005G002082F01LogY * q11EdgeS005G002082F01LogY) = N3.frac (78068496898703667517225) (6142618529671833622697769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082F01LogY ^ 2) = (q11EdgeS005G002082F01LogY * q11EdgeS005G002082F01LogY) := pow_two q11EdgeS005G002082F01LogY
  have hBridge8 : (q11EdgeS005G002082F01LogY ^ 2) = N3.frac (78068496898703667517225) (6142618529671833622697769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082F01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G002082F01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G002082F01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G002082F01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6142618529671833622697769 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (78068496898703667517225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6142618529671833622697769 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G002082F01LogY ^ 2) * q11EdgeS005G002082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G002082F01LogY ^ 2) * q11EdgeS005G002082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G002082F01LogY ^ 2) * q11EdgeS005G002082F01LogH6)) = q11EdgeS005G002082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G002082F01LogY ^ 2) 5 0 q11EdgeS005G002082F01LogH6 q11EdgeS005G002082F01LogH5 q11EdgeS005G002082F01LogH6_exact hBridge32
theorem q11EdgeS005G002082F01LogH4_exact : hsum (q11EdgeS005G002082F01LogY ^ 2) 4 2 = q11EdgeS005G002082F01LogH4 := by
  have hBridge1 : q11EdgeS005G002082F01LogY = N3.frac (279407403085) (2478430658637) := by simp only [q11EdgeS005G002082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2478430658637 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2478430658637 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6142618529671833622697769 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (279407403085 : Int) * (279407403085 : Int) * (6142618529671833622697769 : Int) = (78068496898703667517225 : Int) * 2478430658637 * 2478430658637 := by decide +kernel
  have hBridge6 : (q11EdgeS005G002082F01LogY * q11EdgeS005G002082F01LogY) = N3.frac (78068496898703667517225) (6142618529671833622697769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082F01LogY ^ 2) = (q11EdgeS005G002082F01LogY * q11EdgeS005G002082F01LogY) := pow_two q11EdgeS005G002082F01LogY
  have hBridge8 : (q11EdgeS005G002082F01LogY ^ 2) = N3.frac (78068496898703667517225) (6142618529671833622697769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082F01LogH4 = N3.frac (7585713366497611428592276) (67568803826390169849675459) := by simp only [q11EdgeS005G002082F01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G002082F01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G002082F01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6142618529671833622697769 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (67568803826390169849675459 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (78068496898703667517225 : Int) * (1 : Int) * (67568803826390169849675459 : Int) = (78068496898703667517225 : Int) * 6142618529671833622697769 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G002082F01LogY ^ 2) * q11EdgeS005G002082F01LogH5) = N3.frac (78068496898703667517225) (67568803826390169849675459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (67568803826390169849675459 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (67568803826390169849675459 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 67568803826390169849675459 + (78068496898703667517225 : Int) * 9) * (67568803826390169849675459 : Int) = (7585713366497611428592276 : Int) * 9 * 67568803826390169849675459 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G002082F01LogY ^ 2) * q11EdgeS005G002082F01LogH5)) = N3.frac (7585713366497611428592276) (67568803826390169849675459) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (67568803826390169849675459 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (67568803826390169849675459 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (7585713366497611428592276 : Int) * 67568803826390169849675459 = (7585713366497611428592276 : Int) * 67568803826390169849675459 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G002082F01LogY ^ 2) * q11EdgeS005G002082F01LogH5)) = q11EdgeS005G002082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G002082F01LogY ^ 2) 4 1 q11EdgeS005G002082F01LogH5 q11EdgeS005G002082F01LogH4 q11EdgeS005G002082F01LogH5_exact hBridge32
theorem q11EdgeS005G002082F01LogH3_exact : hsum (q11EdgeS005G002082F01LogY ^ 2) 3 3 = q11EdgeS005G002082F01LogH3 := by
  have hBridge1 : q11EdgeS005G002082F01LogY = N3.frac (279407403085) (2478430658637) := by simp only [q11EdgeS005G002082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2478430658637 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2478430658637 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6142618529671833622697769 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (279407403085 : Int) * (279407403085 : Int) * (6142618529671833622697769 : Int) = (78068496898703667517225 : Int) * 2478430658637 * 2478430658637 := by decide +kernel
  have hBridge6 : (q11EdgeS005G002082F01LogY * q11EdgeS005G002082F01LogY) = N3.frac (78068496898703667517225) (6142618529671833622697769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082F01LogY ^ 2) = (q11EdgeS005G002082F01LogY * q11EdgeS005G002082F01LogY) := pow_two q11EdgeS005G002082F01LogY
  have hBridge8 : (q11EdgeS005G002082F01LogY ^ 2) = N3.frac (78068496898703667517225) (6142618529671833622697769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082F01LogH3 = N3.frac (419194823094733466903311347989403183691928817029671) (2905345704882217455306785419336932387992244853456797) := by simp only [q11EdgeS005G002082F01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G002082F01LogH4 = N3.frac (7585713366497611428592276) (67568803826390169849675459) := by simp only [q11EdgeS005G002082F01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6142618529671833622697769 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (67568803826390169849675459 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (415049386411745350758112202762418912570320693350971 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (78068496898703667517225 : Int) * (7585713366497611428592276 : Int) * (415049386411745350758112202762418912570320693350971 : Int) = (592205240426873735028449318140610160229731954100 : Int) * 6142618529671833622697769 * 67568803826390169849675459 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G002082F01LogY ^ 2) * q11EdgeS005G002082F01LogH4) = N3.frac (592205240426873735028449318140610160229731954100) (415049386411745350758112202762418912570320693350971) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (415049386411745350758112202762418912570320693350971 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2905345704882217455306785419336932387992244853456797 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 415049386411745350758112202762418912570320693350971 + (592205240426873735028449318140610160229731954100 : Int) * 7) * (2905345704882217455306785419336932387992244853456797 : Int) = (419194823094733466903311347989403183691928817029671 : Int) * 7 * 415049386411745350758112202762418912570320693350971 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G002082F01LogY ^ 2) * q11EdgeS005G002082F01LogH4)) = N3.frac (419194823094733466903311347989403183691928817029671) (2905345704882217455306785419336932387992244853456797) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2905345704882217455306785419336932387992244853456797 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2905345704882217455306785419336932387992244853456797 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (419194823094733466903311347989403183691928817029671 : Int) * 2905345704882217455306785419336932387992244853456797 = (419194823094733466903311347989403183691928817029671 : Int) * 2905345704882217455306785419336932387992244853456797 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G002082F01LogY ^ 2) * q11EdgeS005G002082F01LogH4)) = q11EdgeS005G002082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G002082F01LogY ^ 2) 3 2 q11EdgeS005G002082F01LogH4 q11EdgeS005G002082F01LogH3 q11EdgeS005G002082F01LogH4_exact hBridge32
theorem q11EdgeS005G002082F01LogH2_exact : hsum (q11EdgeS005G002082F01LogY ^ 2) 2 4 = q11EdgeS005G002082F01LogH2 := by
  have hBridge1 : q11EdgeS005G002082F01LogY = N3.frac (279407403085) (2478430658637) := by simp only [q11EdgeS005G002082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2478430658637 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2478430658637 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6142618529671833622697769 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (279407403085 : Int) * (279407403085 : Int) * (6142618529671833622697769 : Int) = (78068496898703667517225 : Int) * 2478430658637 * 2478430658637 := by decide +kernel
  have hBridge6 : (q11EdgeS005G002082F01LogY * q11EdgeS005G002082F01LogY) = N3.frac (78068496898703667517225) (6142618529671833622697769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082F01LogY ^ 2) = (q11EdgeS005G002082F01LogY * q11EdgeS005G002082F01LogY) := pow_two q11EdgeS005G002082F01LogY
  have hBridge8 : (q11EdgeS005G002082F01LogY ^ 2) = N3.frac (78068496898703667517225) (6142618529671833622697769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082F01LogH2 = N3.frac (18010059910645602794682505858916755995464738526876840547424369137639072700768) (89232151809559918168375564498932082707616304125039310482186564240902148929465) := by simp only [q11EdgeS005G002082F01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G002082F01LogH3 = N3.frac (419194823094733466903311347989403183691928817029671) (2905345704882217455306785419336932387992244853456797) := by simp only [q11EdgeS005G002082F01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6142618529671833622697769 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2905345704882217455306785419336932387992244853456797 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (17846430361911983633675112899786416541523260825007862096437312848180429785893 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (78068496898703667517225 : Int) * (419194823094733466903311347989403183691928817029671 : Int) * (17846430361911983633675112899786416541523260825007862096437312848180429785893 : Int) = (32725909746723832201478591826067890788295540373795690197411257891728582975 : Int) * 6142618529671833622697769 * 2905345704882217455306785419336932387992244853456797 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G002082F01LogY ^ 2) * q11EdgeS005G002082F01LogH3) = N3.frac (32725909746723832201478591826067890788295540373795690197411257891728582975) (17846430361911983633675112899786416541523260825007862096437312848180429785893) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (17846430361911983633675112899786416541523260825007862096437312848180429785893 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (89232151809559918168375564498932082707616304125039310482186564240902148929465 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 17846430361911983633675112899786416541523260825007862096437312848180429785893 + (32725909746723832201478591826067890788295540373795690197411257891728582975 : Int) * 5) * (89232151809559918168375564498932082707616304125039310482186564240902148929465 : Int) = (18010059910645602794682505858916755995464738526876840547424369137639072700768 : Int) * 5 * 17846430361911983633675112899786416541523260825007862096437312848180429785893 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G002082F01LogY ^ 2) * q11EdgeS005G002082F01LogH3)) = N3.frac (18010059910645602794682505858916755995464738526876840547424369137639072700768) (89232151809559918168375564498932082707616304125039310482186564240902148929465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (89232151809559918168375564498932082707616304125039310482186564240902148929465 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (89232151809559918168375564498932082707616304125039310482186564240902148929465 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (18010059910645602794682505858916755995464738526876840547424369137639072700768 : Int) * 89232151809559918168375564498932082707616304125039310482186564240902148929465 = (18010059910645602794682505858916755995464738526876840547424369137639072700768 : Int) * 89232151809559918168375564498932082707616304125039310482186564240902148929465 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G002082F01LogY ^ 2) * q11EdgeS005G002082F01LogH3)) = q11EdgeS005G002082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G002082F01LogY ^ 2) 2 3 q11EdgeS005G002082F01LogH3 q11EdgeS005G002082F01LogH2 q11EdgeS005G002082F01LogH3_exact hBridge32
theorem q11EdgeS005G002082F01LogH1_exact : hsum (q11EdgeS005G002082F01LogY ^ 2) 1 5 = q11EdgeS005G002082F01LogH1 := by
  have hBridge1 : q11EdgeS005G002082F01LogY = N3.frac (279407403085) (2478430658637) := by simp only [q11EdgeS005G002082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2478430658637 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2478430658637 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6142618529671833622697769 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (279407403085 : Int) * (279407403085 : Int) * (6142618529671833622697769 : Int) = (78068496898703667517225 : Int) * 2478430658637 * 2478430658637 := by decide +kernel
  have hBridge6 : (q11EdgeS005G002082F01LogY * q11EdgeS005G002082F01LogY) = N3.frac (78068496898703667517225) (6142618529671833622697769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082F01LogY ^ 2) = (q11EdgeS005G002082F01LogY * q11EdgeS005G002082F01LogY) := pow_two q11EdgeS005G002082F01LogY
  have hBridge8 : (q11EdgeS005G002082F01LogY ^ 2) = N3.frac (78068496898703667517225) (6142618529671833622697769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082F01LogH1 = N3.frac (36822474937782126864494042281045620660040796439866787132808278623357806923549611569071362607355069999) (109623813829578558497624281541412597569281160932656474085330507141533776051919006212732189005718772717) := by simp only [q11EdgeS005G002082F01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G002082F01LogH2 = N3.frac (18010059910645602794682505858916755995464738526876840547424369137639072700768) (89232151809559918168375564498932082707616304125039310482186564240902148929465) := by simp only [q11EdgeS005G002082F01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6142618529671833622697769 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (89232151809559918168375564498932082707616304125039310482186564240902148929465 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (109623813829578558497624281541412597569281160932656474085330507141533776051919006212732189005718772717 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (78068496898703667517225 : Int) * (18010059910645602794682505858916755995464738526876840547424369137639072700768 : Int) * (109623813829578558497624281541412597569281160932656474085330507141533776051919006212732189005718772717 : Int) = (281203661255940698619281767241421470280409462314629104364776242846548239576609498160632938782145760 : Int) * 6142618529671833622697769 * 89232151809559918168375564498932082707616304125039310482186564240902148929465 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G002082F01LogY ^ 2) * q11EdgeS005G002082F01LogH2) = N3.frac (281203661255940698619281767241421470280409462314629104364776242846548239576609498160632938782145760) (109623813829578558497624281541412597569281160932656474085330507141533776051919006212732189005718772717) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (109623813829578558497624281541412597569281160932656474085330507141533776051919006212732189005718772717 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (109623813829578558497624281541412597569281160932656474085330507141533776051919006212732189005718772717 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 109623813829578558497624281541412597569281160932656474085330507141533776051919006212732189005718772717 + (281203661255940698619281767241421470280409462314629104364776242846548239576609498160632938782145760 : Int) * 3) * (109623813829578558497624281541412597569281160932656474085330507141533776051919006212732189005718772717 : Int) = (36822474937782126864494042281045620660040796439866787132808278623357806923549611569071362607355069999 : Int) * 3 * 109623813829578558497624281541412597569281160932656474085330507141533776051919006212732189005718772717 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G002082F01LogY ^ 2) * q11EdgeS005G002082F01LogH2)) = N3.frac (36822474937782126864494042281045620660040796439866787132808278623357806923549611569071362607355069999) (109623813829578558497624281541412597569281160932656474085330507141533776051919006212732189005718772717) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (109623813829578558497624281541412597569281160932656474085330507141533776051919006212732189005718772717 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (109623813829578558497624281541412597569281160932656474085330507141533776051919006212732189005718772717 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (36822474937782126864494042281045620660040796439866787132808278623357806923549611569071362607355069999 : Int) * 109623813829578558497624281541412597569281160932656474085330507141533776051919006212732189005718772717 = (36822474937782126864494042281045620660040796439866787132808278623357806923549611569071362607355069999 : Int) * 109623813829578558497624281541412597569281160932656474085330507141533776051919006212732189005718772717 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G002082F01LogY ^ 2) * q11EdgeS005G002082F01LogH2)) = q11EdgeS005G002082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G002082F01LogY ^ 2) 1 4 q11EdgeS005G002082F01LogH2 q11EdgeS005G002082F01LogH1 q11EdgeS005G002082F01LogH2_exact hBridge32
theorem q11EdgeS005G002082F01LogH0_exact : hsum (q11EdgeS005G002082F01LogY ^ 2) 0 6 = q11EdgeS005G002082F01LogH0 := by
  have hBridge1 : q11EdgeS005G002082F01LogY = N3.frac (279407403085) (2478430658637) := by simp only [q11EdgeS005G002082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2478430658637 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2478430658637 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6142618529671833622697769 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (279407403085 : Int) * (279407403085 : Int) * (6142618529671833622697769 : Int) = (78068496898703667517225 : Int) * 2478430658637 * 2478430658637 := by decide +kernel
  have hBridge6 : (q11EdgeS005G002082F01LogY * q11EdgeS005G002082F01LogY) = N3.frac (78068496898703667517225) (6142618529671833622697769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082F01LogY ^ 2) = (q11EdgeS005G002082F01LogY * q11EdgeS005G002082F01LogY) := pow_two q11EdgeS005G002082F01LogY
  have hBridge8 : (q11EdgeS005G002082F01LogY ^ 2) = N3.frac (78068496898703667517225) (6142618529671833622697769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082F01LogH0 = N3.frac (676251945393347503161327011459358712687963173260821063775239665800715514639810679610353214932779916412862691478920485707201148) (673377270122864665667688866917642703310530586083835063987430743705867705201894639607533347277770062356336421871188273293968373) := by simp only [q11EdgeS005G002082F01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G002082F01LogH1 = N3.frac (36822474937782126864494042281045620660040796439866787132808278623357806923549611569071362607355069999) (109623813829578558497624281541412597569281160932656474085330507141533776051919006212732189005718772717) := by simp only [q11EdgeS005G002082F01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6142618529671833622697769 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (109623813829578558497624281541412597569281160932656474085330507141533776051919006212732189005718772717 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (673377270122864665667688866917642703310530586083835063987430743705867705201894639607533347277770062356336421871188273293968373 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (78068496898703667517225 : Int) * (36822474937782126864494042281045620660040796439866787132808278623357806923549611569071362607355069999 : Int) * (673377270122864665667688866917642703310530586083835063987430743705867705201894639607533347277770062356336421871188273293968373 : Int) = (2874675270482837493638144541716009377432587176985999787808922094847809437916040002819867655009854056526269607732212413232775 : Int) * 6142618529671833622697769 * 109623813829578558497624281541412597569281160932656474085330507141533776051919006212732189005718772717 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G002082F01LogY ^ 2) * q11EdgeS005G002082F01LogH1) = N3.frac (2874675270482837493638144541716009377432587176985999787808922094847809437916040002819867655009854056526269607732212413232775) (673377270122864665667688866917642703310530586083835063987430743705867705201894639607533347277770062356336421871188273293968373) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (673377270122864665667688866917642703310530586083835063987430743705867705201894639607533347277770062356336421871188273293968373 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (673377270122864665667688866917642703310530586083835063987430743705867705201894639607533347277770062356336421871188273293968373 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 673377270122864665667688866917642703310530586083835063987430743705867705201894639607533347277770062356336421871188273293968373 + (2874675270482837493638144541716009377432587176985999787808922094847809437916040002819867655009854056526269607732212413232775 : Int) * 1) * (673377270122864665667688866917642703310530586083835063987430743705867705201894639607533347277770062356336421871188273293968373 : Int) = (676251945393347503161327011459358712687963173260821063775239665800715514639810679610353214932779916412862691478920485707201148 : Int) * 1 * 673377270122864665667688866917642703310530586083835063987430743705867705201894639607533347277770062356336421871188273293968373 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G002082F01LogY ^ 2) * q11EdgeS005G002082F01LogH1)) = N3.frac (676251945393347503161327011459358712687963173260821063775239665800715514639810679610353214932779916412862691478920485707201148) (673377270122864665667688866917642703310530586083835063987430743705867705201894639607533347277770062356336421871188273293968373) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (673377270122864665667688866917642703310530586083835063987430743705867705201894639607533347277770062356336421871188273293968373 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (673377270122864665667688866917642703310530586083835063987430743705867705201894639607533347277770062356336421871188273293968373 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (676251945393347503161327011459358712687963173260821063775239665800715514639810679610353214932779916412862691478920485707201148 : Int) * 673377270122864665667688866917642703310530586083835063987430743705867705201894639607533347277770062356336421871188273293968373 = (676251945393347503161327011459358712687963173260821063775239665800715514639810679610353214932779916412862691478920485707201148 : Int) * 673377270122864665667688866917642703310530586083835063987430743705867705201894639607533347277770062356336421871188273293968373 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G002082F01LogY ^ 2) * q11EdgeS005G002082F01LogH1)) = q11EdgeS005G002082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G002082F01LogY ^ 2) 0 5 q11EdgeS005G002082F01LogH1 q11EdgeS005G002082F01LogH0 q11EdgeS005G002082F01LogH1_exact hBridge32
theorem q11EdgeS005G002082F01LogP0_exact : (q11EdgeS005G002082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G002082F01LogP0 := by
  have hBridge1 : q11EdgeS005G002082F01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G002082F01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G002082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G002082F01LogP1_exact : (q11EdgeS005G002082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G002082F01LogP1 := by
  have hBridge1 : q11EdgeS005G002082F01LogP1 = N3.frac (78068496898703667517225) (6142618529671833622697769) := by simp only [q11EdgeS005G002082F01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G002082F01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G002082F01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G002082F01LogY = N3.frac (279407403085) (2478430658637) := by simp only [q11EdgeS005G002082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2478430658637 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2478430658637 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6142618529671833622697769 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (279407403085 : Int) * (279407403085 : Int) * (6142618529671833622697769 : Int) = (78068496898703667517225 : Int) * 2478430658637 * 2478430658637 := by decide +kernel
  have hBridge8 : (q11EdgeS005G002082F01LogY * q11EdgeS005G002082F01LogY) = N3.frac (78068496898703667517225) (6142618529671833622697769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082F01LogY ^ 2) = (q11EdgeS005G002082F01LogY * q11EdgeS005G002082F01LogY) := pow_two q11EdgeS005G002082F01LogY
  have hBridge10 : (q11EdgeS005G002082F01LogY ^ 2) = N3.frac (78068496898703667517225) (6142618529671833622697769) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6142618529671833622697769 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6142618529671833622697769 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (78068496898703667517225 : Int) * (6142618529671833622697769 : Int) = (78068496898703667517225 : Int) * 1 * 6142618529671833622697769 := by decide +kernel
  have hBridge15 : (q11EdgeS005G002082F01LogP0 * (q11EdgeS005G002082F01LogY ^ 2)) = N3.frac (78068496898703667517225) (6142618529671833622697769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6142618529671833622697769 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (6142618529671833622697769 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (78068496898703667517225 : Int) * 6142618529671833622697769 = (78068496898703667517225 : Int) * 6142618529671833622697769 := by decide +kernel
  have hBridge19 : (q11EdgeS005G002082F01LogP0 * (q11EdgeS005G002082F01LogY ^ 2)) = q11EdgeS005G002082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082F01LogY ^ 2) 0 q11EdgeS005G002082F01LogP0 q11EdgeS005G002082F01LogP1 q11EdgeS005G002082F01LogP0_exact hBridge19
theorem q11EdgeS005G002082F01LogP2_exact : (q11EdgeS005G002082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G002082F01LogP2 := by
  have hBridge1 : q11EdgeS005G002082F01LogP2 = N3.frac (6094690208022904153175901696110897595671700625) (37731762401067759159828382069310810233665517577361) := by simp only [q11EdgeS005G002082F01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G002082F01LogP1 = N3.frac (78068496898703667517225) (6142618529671833622697769) := by simp only [q11EdgeS005G002082F01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G002082F01LogY = N3.frac (279407403085) (2478430658637) := by simp only [q11EdgeS005G002082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2478430658637 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2478430658637 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6142618529671833622697769 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (279407403085 : Int) * (279407403085 : Int) * (6142618529671833622697769 : Int) = (78068496898703667517225 : Int) * 2478430658637 * 2478430658637 := by decide +kernel
  have hBridge8 : (q11EdgeS005G002082F01LogY * q11EdgeS005G002082F01LogY) = N3.frac (78068496898703667517225) (6142618529671833622697769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082F01LogY ^ 2) = (q11EdgeS005G002082F01LogY * q11EdgeS005G002082F01LogY) := pow_two q11EdgeS005G002082F01LogY
  have hBridge10 : (q11EdgeS005G002082F01LogY ^ 2) = N3.frac (78068496898703667517225) (6142618529671833622697769) := hBridge9.trans hBridge8
  have hInt11 : (6142618529671833622697769 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6142618529671833622697769 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (37731762401067759159828382069310810233665517577361 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (78068496898703667517225 : Int) * (78068496898703667517225 : Int) * (37731762401067759159828382069310810233665517577361 : Int) = (6094690208022904153175901696110897595671700625 : Int) * 6142618529671833622697769 * 6142618529671833622697769 := by decide +kernel
  have hBridge15 : (q11EdgeS005G002082F01LogP1 * (q11EdgeS005G002082F01LogY ^ 2)) = N3.frac (6094690208022904153175901696110897595671700625) (37731762401067759159828382069310810233665517577361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (37731762401067759159828382069310810233665517577361 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (37731762401067759159828382069310810233665517577361 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (6094690208022904153175901696110897595671700625 : Int) * 37731762401067759159828382069310810233665517577361 = (6094690208022904153175901696110897595671700625 : Int) * 37731762401067759159828382069310810233665517577361 := by decide +kernel
  have hBridge19 : (q11EdgeS005G002082F01LogP1 * (q11EdgeS005G002082F01LogY ^ 2)) = q11EdgeS005G002082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082F01LogY ^ 2) 1 q11EdgeS005G002082F01LogP1 q11EdgeS005G002082F01LogP2 q11EdgeS005G002082F01LogP1_exact hBridge19
theorem q11EdgeS005G002082F01LogP3_exact : (q11EdgeS005G002082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G002082F01LogP3 := by
  have hBridge1 : q11EdgeS005G002082F01LogP3 = N3.frac (475803303603595703122099194152585975456894840218609688734987230765625) (231771822881973813424352115581641773266535854870231975278406660365979607609) := by simp only [q11EdgeS005G002082F01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G002082F01LogP2 = N3.frac (6094690208022904153175901696110897595671700625) (37731762401067759159828382069310810233665517577361) := by simp only [q11EdgeS005G002082F01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G002082F01LogY = N3.frac (279407403085) (2478430658637) := by simp only [q11EdgeS005G002082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2478430658637 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2478430658637 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6142618529671833622697769 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (279407403085 : Int) * (279407403085 : Int) * (6142618529671833622697769 : Int) = (78068496898703667517225 : Int) * 2478430658637 * 2478430658637 := by decide +kernel
  have hBridge8 : (q11EdgeS005G002082F01LogY * q11EdgeS005G002082F01LogY) = N3.frac (78068496898703667517225) (6142618529671833622697769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082F01LogY ^ 2) = (q11EdgeS005G002082F01LogY * q11EdgeS005G002082F01LogY) := pow_two q11EdgeS005G002082F01LogY
  have hBridge10 : (q11EdgeS005G002082F01LogY ^ 2) = N3.frac (78068496898703667517225) (6142618529671833622697769) := hBridge9.trans hBridge8
  have hInt11 : (37731762401067759159828382069310810233665517577361 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6142618529671833622697769 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (231771822881973813424352115581641773266535854870231975278406660365979607609 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (6094690208022904153175901696110897595671700625 : Int) * (78068496898703667517225 : Int) * (231771822881973813424352115581641773266535854870231975278406660365979607609 : Int) = (475803303603595703122099194152585975456894840218609688734987230765625 : Int) * 37731762401067759159828382069310810233665517577361 * 6142618529671833622697769 := by decide +kernel
  have hBridge15 : (q11EdgeS005G002082F01LogP2 * (q11EdgeS005G002082F01LogY ^ 2)) = N3.frac (475803303603595703122099194152585975456894840218609688734987230765625) (231771822881973813424352115581641773266535854870231975278406660365979607609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (231771822881973813424352115581641773266535854870231975278406660365979607609 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (231771822881973813424352115581641773266535854870231975278406660365979607609 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (475803303603595703122099194152585975456894840218609688734987230765625 : Int) * 231771822881973813424352115581641773266535854870231975278406660365979607609 = (475803303603595703122099194152585975456894840218609688734987230765625 : Int) * 231771822881973813424352115581641773266535854870231975278406660365979607609 := by decide +kernel
  have hBridge19 : (q11EdgeS005G002082F01LogP2 * (q11EdgeS005G002082F01LogY ^ 2)) = q11EdgeS005G002082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082F01LogY ^ 2) 2 q11EdgeS005G002082F01LogP2 q11EdgeS005G002082F01LogP3 q11EdgeS005G002082F01LogP2_exact hBridge19
theorem q11EdgeS005G002082F01LogP4_exact : (q11EdgeS005G002082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G002082F01LogP4 := by
  have hBridge1 : q11EdgeS005G002082F01LogP4 = N3.frac (37145248731770270700167924937948063684614422377481844104104638325009283993196175479625390625) (1423685893890630629839276383654709059341313778346187975134162430409529559115831249516002454619724321) := by simp only [q11EdgeS005G002082F01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G002082F01LogP3 = N3.frac (475803303603595703122099194152585975456894840218609688734987230765625) (231771822881973813424352115581641773266535854870231975278406660365979607609) := by simp only [q11EdgeS005G002082F01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G002082F01LogY = N3.frac (279407403085) (2478430658637) := by simp only [q11EdgeS005G002082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2478430658637 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2478430658637 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6142618529671833622697769 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (279407403085 : Int) * (279407403085 : Int) * (6142618529671833622697769 : Int) = (78068496898703667517225 : Int) * 2478430658637 * 2478430658637 := by decide +kernel
  have hBridge8 : (q11EdgeS005G002082F01LogY * q11EdgeS005G002082F01LogY) = N3.frac (78068496898703667517225) (6142618529671833622697769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082F01LogY ^ 2) = (q11EdgeS005G002082F01LogY * q11EdgeS005G002082F01LogY) := pow_two q11EdgeS005G002082F01LogY
  have hBridge10 : (q11EdgeS005G002082F01LogY ^ 2) = N3.frac (78068496898703667517225) (6142618529671833622697769) := hBridge9.trans hBridge8
  have hInt11 : (231771822881973813424352115581641773266535854870231975278406660365979607609 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6142618529671833622697769 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1423685893890630629839276383654709059341313778346187975134162430409529559115831249516002454619724321 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (475803303603595703122099194152585975456894840218609688734987230765625 : Int) * (78068496898703667517225 : Int) * (1423685893890630629839276383654709059341313778346187975134162430409529559115831249516002454619724321 : Int) = (37145248731770270700167924937948063684614422377481844104104638325009283993196175479625390625 : Int) * 231771822881973813424352115581641773266535854870231975278406660365979607609 * 6142618529671833622697769 := by decide +kernel
  have hBridge15 : (q11EdgeS005G002082F01LogP3 * (q11EdgeS005G002082F01LogY ^ 2)) = N3.frac (37145248731770270700167924937948063684614422377481844104104638325009283993196175479625390625) (1423685893890630629839276383654709059341313778346187975134162430409529559115831249516002454619724321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1423685893890630629839276383654709059341313778346187975134162430409529559115831249516002454619724321 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1423685893890630629839276383654709059341313778346187975134162430409529559115831249516002454619724321 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (37145248731770270700167924937948063684614422377481844104104638325009283993196175479625390625 : Int) * 1423685893890630629839276383654709059341313778346187975134162430409529559115831249516002454619724321 = (37145248731770270700167924937948063684614422377481844104104638325009283993196175479625390625 : Int) * 1423685893890630629839276383654709059341313778346187975134162430409529559115831249516002454619724321 := by decide +kernel
  have hBridge19 : (q11EdgeS005G002082F01LogP3 * (q11EdgeS005G002082F01LogY ^ 2)) = q11EdgeS005G002082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082F01LogY ^ 2) 3 q11EdgeS005G002082F01LogP3 q11EdgeS005G002082F01LogP4 q11EdgeS005G002082F01LogP3_exact hBridge19
theorem q11EdgeS005G002082F01LogP5_exact : (q11EdgeS005G002082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G002082F01LogP5 := by
  have hBridge1 : q11EdgeS005G002082F01LogP5 = N3.frac (2899873735417783717156469802459948578379093559861451947518402677131649018525802544029165756801964203444164541015625) (8745159352244995658021933336592762380656241377712143688148451216959320846777852462435498016594416394238135348976471081739849) := by simp only [q11EdgeS005G002082F01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G002082F01LogP4 = N3.frac (37145248731770270700167924937948063684614422377481844104104638325009283993196175479625390625) (1423685893890630629839276383654709059341313778346187975134162430409529559115831249516002454619724321) := by simp only [q11EdgeS005G002082F01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G002082F01LogY = N3.frac (279407403085) (2478430658637) := by simp only [q11EdgeS005G002082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2478430658637 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2478430658637 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6142618529671833622697769 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (279407403085 : Int) * (279407403085 : Int) * (6142618529671833622697769 : Int) = (78068496898703667517225 : Int) * 2478430658637 * 2478430658637 := by decide +kernel
  have hBridge8 : (q11EdgeS005G002082F01LogY * q11EdgeS005G002082F01LogY) = N3.frac (78068496898703667517225) (6142618529671833622697769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082F01LogY ^ 2) = (q11EdgeS005G002082F01LogY * q11EdgeS005G002082F01LogY) := pow_two q11EdgeS005G002082F01LogY
  have hBridge10 : (q11EdgeS005G002082F01LogY ^ 2) = N3.frac (78068496898703667517225) (6142618529671833622697769) := hBridge9.trans hBridge8
  have hInt11 : (1423685893890630629839276383654709059341313778346187975134162430409529559115831249516002454619724321 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6142618529671833622697769 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8745159352244995658021933336592762380656241377712143688148451216959320846777852462435498016594416394238135348976471081739849 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (37145248731770270700167924937948063684614422377481844104104638325009283993196175479625390625 : Int) * (78068496898703667517225 : Int) * (8745159352244995658021933336592762380656241377712143688148451216959320846777852462435498016594416394238135348976471081739849 : Int) = (2899873735417783717156469802459948578379093559861451947518402677131649018525802544029165756801964203444164541015625 : Int) * 1423685893890630629839276383654709059341313778346187975134162430409529559115831249516002454619724321 * 6142618529671833622697769 := by decide +kernel
  have hBridge15 : (q11EdgeS005G002082F01LogP4 * (q11EdgeS005G002082F01LogY ^ 2)) = N3.frac (2899873735417783717156469802459948578379093559861451947518402677131649018525802544029165756801964203444164541015625) (8745159352244995658021933336592762380656241377712143688148451216959320846777852462435498016594416394238135348976471081739849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8745159352244995658021933336592762380656241377712143688148451216959320846777852462435498016594416394238135348976471081739849 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (8745159352244995658021933336592762380656241377712143688148451216959320846777852462435498016594416394238135348976471081739849 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2899873735417783717156469802459948578379093559861451947518402677131649018525802544029165756801964203444164541015625 : Int) * 8745159352244995658021933336592762380656241377712143688148451216959320846777852462435498016594416394238135348976471081739849 = (2899873735417783717156469802459948578379093559861451947518402677131649018525802544029165756801964203444164541015625 : Int) * 8745159352244995658021933336592762380656241377712143688148451216959320846777852462435498016594416394238135348976471081739849 := by decide +kernel
  have hBridge19 : (q11EdgeS005G002082F01LogP4 * (q11EdgeS005G002082F01LogY ^ 2)) = q11EdgeS005G002082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082F01LogY ^ 2) 4 q11EdgeS005G002082F01LogP4 q11EdgeS005G002082F01LogP5 q11EdgeS005G002082F01LogP4_exact hBridge19
theorem q11EdgeS005G002082F01LogP6_exact : (q11EdgeS005G002082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G002082F01LogP6 := by
  have hBridge1 : q11EdgeS005G002082F01LogP6 = N3.frac (226388783720095467808532190570338693103170453659744723754730173004460952352221381190837594812179556632964626693520794138522096523681640625) (53718177882033040165178105562117283130981146557753722042413818605224960516589351490941926581230606529912136919691008186748116049005625065637610696881) := by simp only [q11EdgeS005G002082F01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G002082F01LogP5 = N3.frac (2899873735417783717156469802459948578379093559861451947518402677131649018525802544029165756801964203444164541015625) (8745159352244995658021933336592762380656241377712143688148451216959320846777852462435498016594416394238135348976471081739849) := by simp only [q11EdgeS005G002082F01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G002082F01LogY = N3.frac (279407403085) (2478430658637) := by simp only [q11EdgeS005G002082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2478430658637 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2478430658637 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6142618529671833622697769 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (279407403085 : Int) * (279407403085 : Int) * (6142618529671833622697769 : Int) = (78068496898703667517225 : Int) * 2478430658637 * 2478430658637 := by decide +kernel
  have hBridge8 : (q11EdgeS005G002082F01LogY * q11EdgeS005G002082F01LogY) = N3.frac (78068496898703667517225) (6142618529671833622697769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082F01LogY ^ 2) = (q11EdgeS005G002082F01LogY * q11EdgeS005G002082F01LogY) := pow_two q11EdgeS005G002082F01LogY
  have hBridge10 : (q11EdgeS005G002082F01LogY ^ 2) = N3.frac (78068496898703667517225) (6142618529671833622697769) := hBridge9.trans hBridge8
  have hInt11 : (8745159352244995658021933336592762380656241377712143688148451216959320846777852462435498016594416394238135348976471081739849 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6142618529671833622697769 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (53718177882033040165178105562117283130981146557753722042413818605224960516589351490941926581230606529912136919691008186748116049005625065637610696881 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2899873735417783717156469802459948578379093559861451947518402677131649018525802544029165756801964203444164541015625 : Int) * (78068496898703667517225 : Int) * (53718177882033040165178105562117283130981146557753722042413818605224960516589351490941926581230606529912136919691008186748116049005625065637610696881 : Int) = (226388783720095467808532190570338693103170453659744723754730173004460952352221381190837594812179556632964626693520794138522096523681640625 : Int) * 8745159352244995658021933336592762380656241377712143688148451216959320846777852462435498016594416394238135348976471081739849 * 6142618529671833622697769 := by decide +kernel
  have hBridge15 : (q11EdgeS005G002082F01LogP5 * (q11EdgeS005G002082F01LogY ^ 2)) = N3.frac (226388783720095467808532190570338693103170453659744723754730173004460952352221381190837594812179556632964626693520794138522096523681640625) (53718177882033040165178105562117283130981146557753722042413818605224960516589351490941926581230606529912136919691008186748116049005625065637610696881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (53718177882033040165178105562117283130981146557753722042413818605224960516589351490941926581230606529912136919691008186748116049005625065637610696881 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (53718177882033040165178105562117283130981146557753722042413818605224960516589351490941926581230606529912136919691008186748116049005625065637610696881 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (226388783720095467808532190570338693103170453659744723754730173004460952352221381190837594812179556632964626693520794138522096523681640625 : Int) * 53718177882033040165178105562117283130981146557753722042413818605224960516589351490941926581230606529912136919691008186748116049005625065637610696881 = (226388783720095467808532190570338693103170453659744723754730173004460952352221381190837594812179556632964626693520794138522096523681640625 : Int) * 53718177882033040165178105562117283130981146557753722042413818605224960516589351490941926581230606529912136919691008186748116049005625065637610696881 := by decide +kernel
  have hBridge19 : (q11EdgeS005G002082F01LogP5 * (q11EdgeS005G002082F01LogY ^ 2)) = q11EdgeS005G002082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082F01LogY ^ 2) 5 q11EdgeS005G002082F01LogP5 q11EdgeS005G002082F01LogP6 q11EdgeS005G002082F01LogP5_exact hBridge19
def q11EdgeS005G002082F01LogPositive : QI := ⟨((2535336722649 : Rat) / 1099511627776), ((2535336722653 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G002082F01LogPositive_exact : logPos q11EdgeS005G002082F01LogArgument q11EdgeS005G002082F01LogK = q11EdgeS005G002082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G002082F01LogArgument q11EdgeS005G002082F01LogK q11EdgeS005G002082F01LogDown q11EdgeS005G002082F01LogUp q11EdgeS005G002082F01LogY q11EdgeS005G002082F01LogH0 q11EdgeS005G002082F01LogP6 q11EdgeS005G002082F01LogPositive
    q11EdgeS005G002082F01LogDown_exact q11EdgeS005G002082F01LogUp_exact q11EdgeS005G002082F01LogY_exact q11EdgeS005G002082F01LogH0_exact q11EdgeS005G002082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G002082F01LogDown = N3.frac (1378919030861) (1099511627776) := by simp only [q11EdgeS005G002082F01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G002082F01LogUp = N3.frac (689459515431) (549755813888) := by simp only [q11EdgeS005G002082F01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G002082F01LogY = N3.frac (279407403085) (2478430658637) := by simp only [q11EdgeS005G002082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G002082F01LogH0 = N3.frac (676251945393347503161327011459358712687963173260821063775239665800715514639810679610353214932779916412862691478920485707201148) (673377270122864665667688866917642703310530586083835063987430743705867705201894639607533347277770062356336421871188273293968373) := by simp only [q11EdgeS005G002082F01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G002082F01LogP6 = N3.frac (226388783720095467808532190570338693103170453659744723754730173004460952352221381190837594812179556632964626693520794138522096523681640625) (53718177882033040165178105562117283130981146557753722042413818605224960516589351490941926581230606529912136919691008186748116049005625065637610696881) := by simp only [q11EdgeS005G002082F01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1378919030861 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G002082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2478430658637 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2478430658637 ≤ (279407403085 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G002082F01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2478430658637 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (673377270122864665667688866917642703310530586083835063987430743705867705201894639607533347277770062356336421871188273293968373 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1668918871101796535243984919804285445201355500805692964137243017612356438805119482702778621080584906634455438248561044153800792213837287601 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (279407403085 : Int) * (676251945393347503161327011459358712687963173260821063775239665800715514639810679610353214932779916412862691478920485707201148 : Int) * (1668918871101796535243984919804285445201355500805692964137243017612356438805119482702778621080584906634455438248561044153800792213837287601 : Int) = (188949799893534454693275208074323453931612430178921924804306881144861209080378801145977751463948879284761333316808730930655932446410741580 : Int) * 2478430658637 * 673377270122864665667688866917642703310530586083835063987430743705867705201894639607533347277770062356336421871188273293968373 := by decide +kernel
  have hBridge21 : (q11EdgeS005G002082F01LogY * q11EdgeS005G002082F01LogH0) = N3.frac (188949799893534454693275208074323453931612430178921924804306881144861209080378801145977751463948879284761333316808730930655932446410741580) (1668918871101796535243984919804285445201355500805692964137243017612356438805119482702778621080584906634455438248561044153800792213837287601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1668918871101796535243984919804285445201355500805692964137243017612356438805119482702778621080584906634455438248561044153800792213837287601 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1668918871101796535243984919804285445201355500805692964137243017612356438805119482702778621080584906634455438248561044153800792213837287601 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (188949799893534454693275208074323453931612430178921924804306881144861209080378801145977751463948879284761333316808730930655932446410741580 : Int) * (1668918871101796535243984919804285445201355500805692964137243017612356438805119482702778621080584906634455438248561044153800792213837287601 : Int) = (377899599787068909386550416148646907863224860357843849608613762289722418160757602291955502927897758569522666633617461861311864892821483160 : Int) * 1 * 1668918871101796535243984919804285445201355500805692964137243017612356438805119482702778621080584906634455438248561044153800792213837287601 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G002082F01LogY * q11EdgeS005G002082F01LogH0)) = N3.frac (377899599787068909386550416148646907863224860357843849608613762289722418160757602291955502927897758569522666633617461861311864892821483160) (1668918871101796535243984919804285445201355500805692964137243017612356438805119482702778621080584906634455438248561044153800792213837287601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2478430658637 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (53718177882033040165178105562117283130981146557753722042413818605224960516589351490941926581230606529912136919691008186748116049005625065637610696881 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (133136778988946673425177847440730251146558612603162982680817905295057943582682866180555897036237069823913130547609909794808692354555921500346099835829773391611197 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (279407403085 : Int) * (226388783720095467808532190570338693103170453659744723754730173004460952352221381190837594812179556632964626693520794138522096523681640625 : Int) * (133136778988946673425177847440730251146558612603162982680817905295057943582682866180555897036237069823913130547609909794808692354555921500346099835829773391611197 : Int) = (63254702146803600188660195372884659268849656437170607468339868124069206817020098349543797162458558247543332849103115285691348749571593410323486328125 : Int) * 2478430658637 * 53718177882033040165178105562117283130981146557753722042413818605224960516589351490941926581230606529912136919691008186748116049005625065637610696881 := by decide +kernel
  have hBridge31 : (q11EdgeS005G002082F01LogY * q11EdgeS005G002082F01LogP6) = N3.frac (63254702146803600188660195372884659268849656437170607468339868124069206817020098349543797162458558247543332849103115285691348749571593410323486328125) (133136778988946673425177847440730251146558612603162982680817905295057943582682866180555897036237069823913130547609909794808692354555921500346099835829773391611197) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2478430658637 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2478430658637 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (6142618529671833622697769 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (279407403085 : Int) * (279407403085 : Int) * (6142618529671833622697769 : Int) = (78068496898703667517225 : Int) * 2478430658637 * 2478430658637 := by decide +kernel
  have hBridge36 : (q11EdgeS005G002082F01LogY * q11EdgeS005G002082F01LogY) = N3.frac (78068496898703667517225) (6142618529671833622697769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G002082F01LogY ^ 2) = (q11EdgeS005G002082F01LogY * q11EdgeS005G002082F01LogY) := pow_two q11EdgeS005G002082F01LogY
  have hBridge38 : (q11EdgeS005G002082F01LogY ^ 2) = N3.frac (78068496898703667517225) (6142618529671833622697769) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (6142618529671833622697769 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (6142618529671833622697769 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 6142618529671833622697769 - (78068496898703667517225 : Int) * 1) * (6142618529671833622697769 : Int) = (6064550032773129955180544 : Int) * 1 * 6142618529671833622697769 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G002082F01LogY ^ 2)) = N3.frac (6064550032773129955180544) (6142618529671833622697769) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (133136778988946673425177847440730251146558612603162982680817905295057943582682866180555897036237069823913130547609909794808692354555921500346099835829773391611197 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (6142618529671833622697769 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (131444701226442795130990830098482304664429488016511235677091342694772716144141469414780871341330273710192063168016022858219641673591967507563505662360236716982272 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (6064550032773129955180544 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (63254702146803600188660195372884659268849656437170607468339868124069206817020098349543797162458558247543332849103115285691348749571593410323486328125 : Int) * 6142618529671833622697769 * (131444701226442795130990830098482304664429488016511235677091342694772716144141469414780871341330273710192063168016022858219641673591967507563505662360236716982272 : Int) = (63254702146803600188660195372884659268849656437170607468339868124069206817020098349543797162458558247543332849103115285691348749571593410323486328125 : Int) * 133136778988946673425177847440730251146558612603162982680817905295057943582682866180555897036237069823913130547609909794808692354555921500346099835829773391611197 * (6064550032773129955180544 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G002082F01LogY * q11EdgeS005G002082F01LogP6) / ((1 : Rat) - (q11EdgeS005G002082F01LogY ^ 2))) = N3.frac (63254702146803600188660195372884659268849656437170607468339868124069206817020098349543797162458558247543332849103115285691348749571593410323486328125) (131444701226442795130990830098482304664429488016511235677091342694772716144141469414780871341330273710192063168016022858219641673591967507563505662360236716982272) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (131444701226442795130990830098482304664429488016511235677091342694772716144141469414780871341330273710192063168016022858219641673591967507563505662360236716982272 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (65722350613221397565495415049241152332214744008255617838545671347386358072070734707390435670665136855096031584008011429109820836795983753781752831180118358491136 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (63254702146803600188660195372884659268849656437170607468339868124069206817020098349543797162458558247543332849103115285691348749571593410323486328125 : Int) * (65722350613221397565495415049241152332214744008255617838545671347386358072070734707390435670665136855096031584008011429109820836795983753781752831180118358491136 : Int) = (63254702146803600188660195372884659268849656437170607468339868124069206817020098349543797162458558247543332849103115285691348749571593410323486328125 : Int) * 1 * 131444701226442795130990830098482304664429488016511235677091342694772716144141469414780871341330273710192063168016022858219641673591967507563505662360236716982272 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G002082F01LogY * q11EdgeS005G002082F01LogP6) / ((1 : Rat) - (q11EdgeS005G002082F01LogY ^ 2)))) = N3.frac (63254702146803600188660195372884659268849656437170607468339868124069206817020098349543797162458558247543332849103115285691348749571593410323486328125) (65722350613221397565495415049241152332214744008255617838545671347386358072070734707390435670665136855096031584008011429109820836795983753781752831180118358491136) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS005G002082F01LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS005G002082F01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS005G002082F01LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G002082F01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((689459515431 : Int) * 1099511627776 - (1378919030861 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G002082F01LogUp - q11EdgeS005G002082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1378919030861 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1378919030861 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1378919030861 : Int) = (1 : Int) * 1099511627776 * (1378919030861 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G002082F01LogUp - q11EdgeS005G002082F01LogDown) / q11EdgeS005G002082F01LogDown) = N3.frac (1) (1378919030861) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1668918871101796535243984919804285445201355500805692964137243017612356438805119482702778621080584906634455438248561044153800792213837287601 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (65722350613221397565495415049241152332214744008255617838545671347386358072070734707390435670665136855096031584008011429109820836795983753781752831180118358491136 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (1686873665739349204181048986263856243193511762878560857856005564582916523849815524156354515547071845947464810656205626680485401477763583013731656000289704534605824 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((377899599787068909386550416148646907863224860357843849608613762289722418160757602291955502927897758569522666633617461861311864892821483160 : Int) * 65722350613221397565495415049241152332214744008255617838545671347386358072070734707390435670665136855096031584008011429109820836795983753781752831180118358491136 - (63254702146803600188660195372884659268849656437170607468339868124069206817020098349543797162458558247543332849103115285691348749571593410323486328125 : Int) * 1668918871101796535243984919804285445201355500805692964137243017612356438805119482702778621080584906634455438248561044153800792213837287601) * (1686873665739349204181048986263856243193511762878560857856005564582916523849815524156354515547071845947464810656205626680485401477763583013731656000289704534605824 : Int) = (381965171710646704020320628839119270294952859416546682046699445758838838378667432248009045928071996008559186805929788982853390024082303990112213028090633793517965 : Int) * 1668918871101796535243984919804285445201355500805692964137243017612356438805119482702778621080584906634455438248561044153800792213837287601 * 65722350613221397565495415049241152332214744008255617838545671347386358072070734707390435670665136855096031584008011429109820836795983753781752831180118358491136 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G002082F01LogY * q11EdgeS005G002082F01LogH0)) - ((2 : Rat) * ((q11EdgeS005G002082F01LogY * q11EdgeS005G002082F01LogP6) / ((1 : Rat) - (q11EdgeS005G002082F01LogY ^ 2))))) = N3.frac (381965171710646704020320628839119270294952859416546682046699445758838838378667432248009045928071996008559186805929788982853390024082303990112213028090633793517965) (1686873665739349204181048986263856243193511762878560857856005564582916523849815524156354515547071845947464810656205626680485401477763583013731656000289704534605824) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G002082F01LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1686873665739349204181048986263856243193511762878560857856005564582916523849815524156354515547071845947464810656205626680485401477763583013731656000289704534605824 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (804364045018839456644558423168113824459796792449264935424807340899904500889690172269990213178192065213901906326391995754473400820619384295335605621476032512000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((381965171710646704020320628839119270294952859416546682046699445758838838378667432248009045928071996008559186805929788982853390024082303990112213028090633793517965 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 1686873665739349204181048986263856243193511762878560857856005564582916523849815524156354515547071845947464810656205626680485401477763583013731656000289704534605824) * (804364045018839456644558423168113824459796792449264935424807340899904500889690172269990213178192065213901906326391995754473400820619384295335605621476032512000000000000000000000 : Int) = (1854763196856877919144517106186476658384004105720830220273069113572714903688688022143224297361149272499298580739415192924886787676269364827517320888270811974417568537395981937137 : Int) * 1686873665739349204181048986263856243193511762878560857856005564582916523849815524156354515547071845947464810656205626680485401477763583013731656000289704534605824 * 1000000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G002082F01LogY * q11EdgeS005G002082F01LogH0)) - ((2 : Rat) * ((q11EdgeS005G002082F01LogY * q11EdgeS005G002082F01LogP6) / ((1 : Rat) - (q11EdgeS005G002082F01LogY ^ 2))))) + ((q11EdgeS005G002082F01LogK : Rat) * L2.lo)) = N3.frac (1854763196856877919144517106186476658384004105720830220273069113572714903688688022143224297361149272499298580739415192924886787676269364827517320888270811974417568537395981937137) (804364045018839456644558423168113824459796792449264935424807340899904500889690172269990213178192065213901906326391995754473400820619384295335605621476032512000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1668918871101796535243984919804285445201355500805692964137243017612356438805119482702778621080584906634455438248561044153800792213837287601 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (65722350613221397565495415049241152332214744008255617838545671347386358072070734707390435670665136855096031584008011429109820836795983753781752831180118358491136 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (5060620997218047612543146958791568729580535288635682573568016693748749571549446572469063546641215537842394431968616880041456204433290749041194968000869113603817472 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((377899599787068909386550416148646907863224860357843849608613762289722418160757602291955502927897758569522666633617461861311864892821483160 : Int) * 65722350613221397565495415049241152332214744008255617838545671347386358072070734707390435670665136855096031584008011429109820836795983753781752831180118358491136 + (63254702146803600188660195372884659268849656437170607468339868124069206817020098349543797162458558247543332849103115285691348749571593410323486328125 : Int) * 1668918871101796535243984919804285445201355500805692964137243017612356438805119482702778621080584906634455438248561044153800792213837287601) * (5060620997218047612543146958791568729580535288635682573568016693748749571549446572469063546641215537842394431968616880041456204433290749041194968000869113603817472 : Int) = (1145895515141681336191569640946411480972282815777042893231422610826640854827108954593848232930045732788696178387911040207322049826243379677770664469461718275085145 : Int) * 1668918871101796535243984919804285445201355500805692964137243017612356438805119482702778621080584906634455438248561044153800792213837287601 * 65722350613221397565495415049241152332214744008255617838545671347386358072070734707390435670665136855096031584008011429109820836795983753781752831180118358491136 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G002082F01LogY * q11EdgeS005G002082F01LogH0)) + ((2 : Rat) * ((q11EdgeS005G002082F01LogY * q11EdgeS005G002082F01LogP6) / ((1 : Rat) - (q11EdgeS005G002082F01LogY ^ 2))))) = N3.frac (1145895515141681336191569640946411480972282815777042893231422610826640854827108954593848232930045732788696178387911040207322049826243379677770664469461718275085145) (5060620997218047612543146958791568729580535288635682573568016693748749571549446572469063546641215537842394431968616880041456204433290749041194968000869113603817472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (5060620997218047612543146958791568729580535288635682573568016693748749571549446572469063546641215537842394431968616880041456204433290749041194968000869113603817472 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1378919030861 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (5060620997218047612543146958791568729580535288635682573568016693748749571549446572469063546641215537842394431968616880041456204433290749041194968000869113603817472 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((1145895515141681336191569640946411480972282815777042893231422610826640854827108954593848232930045732788696178387911040207322049826243379677770664469461718275085145 : Int) * 1378919030861 + (1 : Int) * 5060620997218047612543146958791568729580535288635682573568016693748749571549446572469063546641215537842394431968616880041456204433290749041194968000869113603817472) * (5060620997218047612543146958791568729580535288635682573568016693748749571549446572469063546641215537842394431968616880041456204433290749041194968000869113603817472 : Int) = (1145895515145351327600752082216539622597256429195430667700967649127613275750628659123851695839783139184021151625438694368754071434537875112859213634984478619095897 : Int) * 5060620997218047612543146958791568729580535288635682573568016693748749571549446572469063546641215537842394431968616880041456204433290749041194968000869113603817472 * 1378919030861 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G002082F01LogY * q11EdgeS005G002082F01LogH0)) + ((2 : Rat) * ((q11EdgeS005G002082F01LogY * q11EdgeS005G002082F01LogP6) / ((1 : Rat) - (q11EdgeS005G002082F01LogY ^ 2))))) + ((q11EdgeS005G002082F01LogUp - q11EdgeS005G002082F01LogDown) / q11EdgeS005G002082F01LogDown)) = N3.frac (1145895515145351327600752082216539622597256429195430667700967649127613275750628659123851695839783139184021151625438694368754071434537875112859213634984478619095897) (5060620997218047612543146958791568729580535288635682573568016693748749571549446572469063546641215537842394431968616880041456204433290749041194968000869113603817472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G002082F01LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (5060620997218047612543146958791568729580535288635682573568016693748749571549446572469063546641215537842394431968616880041456204433290749041194968000869113603817472 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (2413092135056518369933675269504341473379390377347794806274422022699713502669070516809970639534576195641705718979175987263420202461858152886006816864428097536000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((1145895515145351327600752082216539622597256429195430667700967649127613275750628659123851695839783139184021151625438694368754071434537875112859213634984478619095897 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 5060620997218047612543146958791568729580535288635682573568016693748749571549446572469063546641215537842394431968616880041456204433290749041194968000869113603817472) * (2413092135056518369933675269504341473379390377347794806274422022699713502669070516809970639534576195641705718979175987263420202461858152886006816864428097536000000000000000000000 : Int) = (5564289590577028723346833740954581091785440553085382910760847678527232372969126129866691671251679538839863697734857142473295981552499659892520788560127820542806074611670390260269 : Int) * 5060620997218047612543146958791568729580535288635682573568016693748749571549446572469063546641215537842394431968616880041456204433290749041194968000869113603817472 * 500000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G002082F01LogY * q11EdgeS005G002082F01LogH0)) + ((2 : Rat) * ((q11EdgeS005G002082F01LogY * q11EdgeS005G002082F01LogP6) / ((1 : Rat) - (q11EdgeS005G002082F01LogY ^ 2))))) + ((q11EdgeS005G002082F01LogUp - q11EdgeS005G002082F01LogDown) / q11EdgeS005G002082F01LogDown)) + ((q11EdgeS005G002082F01LogK : Rat) * L2.hi)) = N3.frac (5564289590577028723346833740954581091785440553085382910760847678527232372969126129866691671251679538839863697734857142473295981552499659892520788560127820542806074611670390260269) (2413092135056518369933675269504341473379390377347794806274422022699713502669070516809970639534576195641705718979175987263420202461858152886006816864428097536000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (804364045018839456644558423168113824459796792449264935424807340899904500889690172269990213178192065213901906326391995754473400820619384295335605621476032512000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (2535336722649 : Int) * 804364045018839456644558423168113824459796792449264935424807340899904500889690172269990213178192065213901906326391995754473400820619384295335605621476032512000000000000000000000 ≤ (1854763196856877919144517106186476658384004105720830220273069113572714903688688022143224297361149272499298580739415192924886787676269364827517320888270811974417568537395981937137 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (1854763196856877919144517106186476658384004105720830220273069113572714903688688022143224297361149272499298580739415192924886787676269364827517320888270811974417568537395981937137 : Int) * 1099511627776 < ((2535336722649 : Int)+1) * 804364045018839456644558423168113824459796792449264935424807340899904500889690172269990213178192065213901906326391995754473400820619384295335605621476032512000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G002082F01LogY * q11EdgeS005G002082F01LogH0)) - ((2 : Rat) * ((q11EdgeS005G002082F01LogY * q11EdgeS005G002082F01LogP6) / ((1 : Rat) - (q11EdgeS005G002082F01LogY ^ 2))))) + ((q11EdgeS005G002082F01LogK : Rat) * L2.lo))) = N3.frac (2535336722649) 1099511627776 := root129_rdn_cert (2535336722649 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (2413092135056518369933675269504341473379390377347794806274422022699713502669070516809970639534576195641705718979175987263420202461858152886006816864428097536000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((2535336722653 : Int)-1) * 2413092135056518369933675269504341473379390377347794806274422022699713502669070516809970639534576195641705718979175987263420202461858152886006816864428097536000000000000000000000 < (5564289590577028723346833740954581091785440553085382910760847678527232372969126129866691671251679538839863697734857142473295981552499659892520788560127820542806074611670390260269 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (5564289590577028723346833740954581091785440553085382910760847678527232372969126129866691671251679538839863697734857142473295981552499659892520788560127820542806074611670390260269 : Int) * 1099511627776 ≤ (2535336722653 : Int) * 2413092135056518369933675269504341473379390377347794806274422022699713502669070516809970639534576195641705718979175987263420202461858152886006816864428097536000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G002082F01LogY * q11EdgeS005G002082F01LogH0)) + ((2 : Rat) * ((q11EdgeS005G002082F01LogY * q11EdgeS005G002082F01LogP6) / ((1 : Rat) - (q11EdgeS005G002082F01LogY ^ 2))))) + ((q11EdgeS005G002082F01LogUp - q11EdgeS005G002082F01LogDown) / q11EdgeS005G002082F01LogDown)) + ((q11EdgeS005G002082F01LogK : Rat) * L2.hi))) = N3.frac (2535336722653) 1099511627776 := root129_rup_cert (2535336722653 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G002082F01LogPositive.lo = N3.frac (2535336722649) (1099511627776) := by simp only [q11EdgeS005G002082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G002082F01LogPositive.hi = N3.frac (2535336722653) (1099511627776) := by simp only [q11EdgeS005G002082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (2535336722649 : Int) * 1099511627776 = (2535336722649 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G002082F01LogY * q11EdgeS005G002082F01LogH0)) - ((2 : Rat) * ((q11EdgeS005G002082F01LogY * q11EdgeS005G002082F01LogP6) / ((1 : Rat) - (q11EdgeS005G002082F01LogY ^ 2))))) + ((q11EdgeS005G002082F01LogK : Rat) * L2.lo))) = q11EdgeS005G002082F01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (2535336722653 : Int) * 1099511627776 = (2535336722653 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G002082F01LogY * q11EdgeS005G002082F01LogH0)) + ((2 : Rat) * ((q11EdgeS005G002082F01LogY * q11EdgeS005G002082F01LogP6) / ((1 : Rat) - (q11EdgeS005G002082F01LogY ^ 2))))) + ((q11EdgeS005G002082F01LogUp - q11EdgeS005G002082F01LogDown) / q11EdgeS005G002082F01LogDown)) + ((q11EdgeS005G002082F01LogK : Rat) * L2.hi))) = q11EdgeS005G002082F01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G002082F01LogValue : QI := ⟨((2535336722649 : Rat) / 1099511627776), ((2535336722653 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G002082F01LogValue_exact : logI q11EdgeS005G002082F01LogArgument = q11EdgeS005G002082F01LogValue := by
  refine q11LogI082_exact q11EdgeS005G002082F01LogArgument q11EdgeS005G002082F01LogK q11EdgeS005G002082F01LogPositive q11EdgeS005G002082F01LogValue q11EdgeS005G002082F01LogK_exact q11EdgeS005G002082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G002082F01LogArgument = N3.frac (2442489309530855431129977721256129700934441) (243446618006775326481245492220636025000000) := by simp only [q11EdgeS005G002082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (243446618006775326481245492220636025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 243446618006775326481245492220636025000000 < (2442489309530855431129977721256129700934441 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G002082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G002082F01LogPositive.lo = N3.frac (2535336722649) (1099511627776) := by simp only [q11EdgeS005G002082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G002082F01LogPositive.hi = N3.frac (2535336722653) (1099511627776) := by simp only [q11EdgeS005G002082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G002082F01LogValue.lo = N3.frac (2535336722649) (1099511627776) := by simp only [q11EdgeS005G002082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G002082F01LogValue.hi = N3.frac (2535336722653) (1099511627776) := by simp only [q11EdgeS005G002082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (2535336722649 : Int) * 1099511627776 = (2535336722649 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G002082F01LogPositive.lo = q11EdgeS005G002082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2535336722653 : Int) * 1099511627776 = (2535336722653 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G002082F01LogPositive.hi = q11EdgeS005G002082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G002082F01AtanMagnitude : Rat := ((1464933002898847729229 : Rat) / 544481961637500000000)
def q11EdgeS005G002082F01AtanReduced : Rat := ((544481961637500000000 : Rat) / 1464933002898847729229)
def q11EdgeS005G002082F01AtanRatio : Rat := ((712994843651152270771 : Rat) / 6404213973232890916916)
def q11EdgeS005G002082F01AtanDown : Rat := ((61205490979 : Rat) / 549755813888)
def q11EdgeS005G002082F01AtanUp : Rat := ((122410981959 : Rat) / 1099511627776)
def q11EdgeS005G002082F01AtanIndex : Nat := 1
theorem q11EdgeS005G002082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G002082F01AtanArgument = q11EdgeS005G002082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS005G002082F01AtanArgument = N3.frac (1464933002898847729229) (544481961637500000000) := by simp only [q11EdgeS005G002082F01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (544481961637500000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 544481961637500000000 ≤ (1464933002898847729229 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G002082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G002082F01AtanMagnitude = N3.frac (1464933002898847729229) (544481961637500000000) := by simp only [q11EdgeS005G002082F01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (544481961637500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (544481961637500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1464933002898847729229 : Int) * 544481961637500000000 = (1464933002898847729229 : Int) * 544481961637500000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G002082F01AtanArgument = q11EdgeS005G002082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G002082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS005G002082F01AtanMagnitude = q11EdgeS005G002082F01AtanReduced := by
  have hBridge1 : q11EdgeS005G002082F01AtanMagnitude = N3.frac (1464933002898847729229) (544481961637500000000) := by simp only [q11EdgeS005G002082F01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (544481961637500000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 544481961637500000000 < (1464933002898847729229 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G002082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (544481961637500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1464933002898847729229 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1464933002898847729229 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 544481961637500000000 * (1464933002898847729229 : Int) = (544481961637500000000 : Int) * 1 * (1464933002898847729229 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G002082F01AtanMagnitude) = N3.frac (544481961637500000000) (1464933002898847729229) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G002082F01AtanReduced = N3.frac (544481961637500000000) (1464933002898847729229) := by simp only [q11EdgeS005G002082F01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (1464933002898847729229 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1464933002898847729229 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (544481961637500000000 : Int) * 1464933002898847729229 = (544481961637500000000 : Int) * 1464933002898847729229 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G002082F01AtanMagnitude) = q11EdgeS005G002082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G002082F01AtanIndex_exact : atIdx q11EdgeS005G002082F01AtanReduced = q11EdgeS005G002082F01AtanIndex := by
  have hBridge1 : q11EdgeS005G002082F01AtanReduced = N3.frac (544481961637500000000) (1464933002898847729229) := by simp only [q11EdgeS005G002082F01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (1464933002898847729229 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 1464933002898847729229 ≤ (544481961637500000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G002082F01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (1464933002898847729229 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (544481961637500000000 : Int) * 8 < (3 : Int) * 1464933002898847729229 := by decide +kernel
  have hBridge25 : q11EdgeS005G002082F01AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G002082F01AtanIndex]
theorem q11EdgeS005G002082F01AtanRatio_exact : (q11EdgeS005G002082F01AtanReduced - (q11EdgeS005G002082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS005G002082F01AtanReduced * ((q11EdgeS005G002082F01AtanIndex : Rat) / 4)) = q11EdgeS005G002082F01AtanRatio := by
  have hBridge1 : q11EdgeS005G002082F01AtanReduced = N3.frac (544481961637500000000) (1464933002898847729229) := by simp only [q11EdgeS005G002082F01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G002082F01AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G002082F01AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G002082F01AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G002082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1464933002898847729229 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5859732011595390916916 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((544481961637500000000 : Int) * 4 - (1 : Int) * 1464933002898847729229) * (5859732011595390916916 : Int) = (712994843651152270771 : Int) * 1464933002898847729229 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G002082F01AtanReduced - ((q11EdgeS005G002082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (712994843651152270771) (5859732011595390916916) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1464933002898847729229 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1464933002898847729229 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (544481961637500000000 : Int) * (1 : Int) * (1464933002898847729229 : Int) = (136120490409375000000 : Int) * 1464933002898847729229 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G002082F01AtanReduced * ((q11EdgeS005G002082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (136120490409375000000) (1464933002898847729229) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1464933002898847729229 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1464933002898847729229 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1464933002898847729229 + (136120490409375000000 : Int) * 1) * (1464933002898847729229 : Int) = (1601053493308222729229 : Int) * 1 * 1464933002898847729229 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G002082F01AtanReduced * ((q11EdgeS005G002082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1601053493308222729229) (1464933002898847729229) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (5859732011595390916916 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1464933002898847729229 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (6404213973232890916916 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1601053493308222729229 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (712994843651152270771 : Int) * 1464933002898847729229 * (6404213973232890916916 : Int) = (712994843651152270771 : Int) * 5859732011595390916916 * (1601053493308222729229 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G002082F01AtanReduced - ((q11EdgeS005G002082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G002082F01AtanReduced * ((q11EdgeS005G002082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (712994843651152270771) (6404213973232890916916) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G002082F01AtanRatio = N3.frac (712994843651152270771) (6404213973232890916916) := by simp only [q11EdgeS005G002082F01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (6404213973232890916916 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (6404213973232890916916 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (712994843651152270771 : Int) * 6404213973232890916916 = (712994843651152270771 : Int) * 6404213973232890916916 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G002082F01AtanReduced - ((q11EdgeS005G002082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G002082F01AtanReduced * ((q11EdgeS005G002082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G002082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G002082F01AtanDown_exact : rdn q11EdgeS005G002082F01AtanRatio = q11EdgeS005G002082F01AtanDown := by
  have hBridge1 : q11EdgeS005G002082F01AtanRatio = N3.frac (712994843651152270771) (6404213973232890916916) := by simp only [q11EdgeS005G002082F01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (6404213973232890916916 : Nat) := by decide +kernel
  have hInt3 : (122410981958 : Int) * 6404213973232890916916 ≤ (712994843651152270771 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (712994843651152270771 : Int) * 1099511627776 < ((122410981958 : Int)+1) * 6404213973232890916916 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G002082F01AtanRatio) = N3.frac (122410981958) 1099511627776 := root129_rdn_cert (122410981958 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G002082F01AtanDown = N3.frac (61205490979) (549755813888) := by simp only [q11EdgeS005G002082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (122410981958 : Int) * 549755813888 = (61205490979 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G002082F01AtanRatio) = q11EdgeS005G002082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G002082F01AtanUp_exact : rup q11EdgeS005G002082F01AtanRatio = q11EdgeS005G002082F01AtanUp := by
  have hBridge1 : q11EdgeS005G002082F01AtanRatio = N3.frac (712994843651152270771) (6404213973232890916916) := by simp only [q11EdgeS005G002082F01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (6404213973232890916916 : Nat) := by decide +kernel
  have hInt3 : ((122410981959 : Int)-1) * 6404213973232890916916 < (712994843651152270771 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (712994843651152270771 : Int) * 1099511627776 ≤ (122410981959 : Int) * 6404213973232890916916 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G002082F01AtanRatio) = N3.frac (122410981959) 1099511627776 := root129_rup_cert (122410981959 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G002082F01AtanUp = N3.frac (122410981959) (1099511627776) := by simp only [q11EdgeS005G002082F01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (122410981959 : Int) * 1099511627776 = (122410981959 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G002082F01AtanRatio) = q11EdgeS005G002082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G002082F01AtanH0 : Rat := ((8701953840423523329059503612692636629029139096285245618386581332664324045412443968484294375223442291425219015614434110157 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS005G002082F01AtanH1 : Rat := ((9565931953928757391672043226360566434540171790855779900466943592763443640022370712431091880659483 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS005G002082F01AtanH2 : Rat := ((18963875987546156201857756879214122053413482992472836227970252450488441917 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS005G002082F01AtanH3 : Rat := ((8956746627725585699473310121867085212468026741359 : Rat) / (693 * 2 ^ 156))
def q11EdgeS005G002082F01AtanH4 : Rat := ((3290830994806406177036015 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G002082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G002082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G002082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G002082F01AtanP1 : Rat := ((3746112125980450378441 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G002082F01AtanP2 : Rat := ((14033356060417769727238620338835100117590481 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G002082F01AtanP3 : Rat := ((52570525306132249000900441609214075583216220218067835697509220121 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G002082F01AtanP4 : Rat := ((196935082318464146267031811141058642388470692493722384279681326850004791193721221811361 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G002082F01AtanP5 : Rat := ((737740899904156725696149015365631182262525607321029684724731059332697390695860504865901060920126795963268201 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G002082F01AtanP6 : Rat := ((2763660130962691192533077254605767011443294727342421547742599223296469588276315206219863127691168664031001775168928223805631254641 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G002082F01AtanH6_exact : hsum (-q11EdgeS005G002082F01AtanDown ^ 2) 6 0 = q11EdgeS005G002082F01AtanH6 := by
  have hBridge1 : q11EdgeS005G002082F01AtanDown = N3.frac (61205490979) (549755813888) := by simp only [q11EdgeS005G002082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (61205490979 : Int) * (61205490979 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3746112125980450378441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G002082F01AtanDown * q11EdgeS005G002082F01AtanDown) = N3.frac (3746112125980450378441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082F01AtanDown ^ 2) = (q11EdgeS005G002082F01AtanDown * q11EdgeS005G002082F01AtanDown) := pow_two q11EdgeS005G002082F01AtanDown
  have hBridge8 : (q11EdgeS005G002082F01AtanDown ^ 2) = N3.frac (3746112125980450378441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G002082F01AtanDown ^ 2)) = N3.frac (-3746112125980450378441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3746112125980450378441) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G002082F01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G002082F01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G002082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G002082F01AtanH5_exact : hsum (-q11EdgeS005G002082F01AtanDown ^ 2) 5 1 = q11EdgeS005G002082F01AtanH5 := by
  have hBridge1 : q11EdgeS005G002082F01AtanDown = N3.frac (61205490979) (549755813888) := by simp only [q11EdgeS005G002082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (61205490979 : Int) * (61205490979 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3746112125980450378441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G002082F01AtanDown * q11EdgeS005G002082F01AtanDown) = N3.frac (3746112125980450378441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082F01AtanDown ^ 2) = (q11EdgeS005G002082F01AtanDown * q11EdgeS005G002082F01AtanDown) := pow_two q11EdgeS005G002082F01AtanDown
  have hBridge8 : (q11EdgeS005G002082F01AtanDown ^ 2) = N3.frac (3746112125980450378441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G002082F01AtanDown ^ 2)) = N3.frac (-3746112125980450378441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3746112125980450378441) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G002082F01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G002082F01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G002082F01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G002082F01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-3746112125980450378441 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G002082F01AtanDown ^ 2)) * q11EdgeS005G002082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G002082F01AtanDown ^ 2)) * q11EdgeS005G002082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G002082F01AtanDown ^ 2)) * q11EdgeS005G002082F01AtanH6)) = q11EdgeS005G002082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G002082F01AtanDown ^ 2) 5 0 q11EdgeS005G002082F01AtanH6 q11EdgeS005G002082F01AtanH5 q11EdgeS005G002082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_da18c265d4c676a5 : q11EdgeS005G002082F01AtanH4 = N3.frac (3290830994806406177036015) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G002082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082F01AtanH4_exact : hsum (-q11EdgeS005G002082F01AtanDown ^ 2) 4 2 = q11EdgeS005G002082F01AtanH4 := by
  have hBridge1 : q11EdgeS005G002082F01AtanDown = N3.frac (61205490979) (549755813888) := by simp only [q11EdgeS005G002082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (61205490979 : Int) * (61205490979 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3746112125980450378441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G002082F01AtanDown * q11EdgeS005G002082F01AtanDown) = N3.frac (3746112125980450378441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082F01AtanDown ^ 2) = (q11EdgeS005G002082F01AtanDown * q11EdgeS005G002082F01AtanDown) := pow_two q11EdgeS005G002082F01AtanDown
  have hBridge8 : (q11EdgeS005G002082F01AtanDown ^ 2) = N3.frac (3746112125980450378441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G002082F01AtanDown ^ 2)) = N3.frac (-3746112125980450378441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3746112125980450378441) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G002082F01AtanH4 = N3.frac (3290830994806406177036015) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_da18c265d4c676a5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G002082F01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G002082F01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3746112125980450378441 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-3746112125980450378441 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G002082F01AtanDown ^ 2)) * q11EdgeS005G002082F01AtanH5) = N3.frac (-3746112125980450378441) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-3746112125980450378441 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3290830994806406177036015 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G002082F01AtanDown ^ 2)) * q11EdgeS005G002082F01AtanH5)) = N3.frac (3290830994806406177036015) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3290830994806406177036015 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3290830994806406177036015 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G002082F01AtanDown ^ 2)) * q11EdgeS005G002082F01AtanH5)) = q11EdgeS005G002082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G002082F01AtanDown ^ 2) 4 1 q11EdgeS005G002082F01AtanH5 q11EdgeS005G002082F01AtanH4 q11EdgeS005G002082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_ba2bb7177ffc8851 : q11EdgeS005G002082F01AtanH3 = N3.frac (8956746627725585699473310121867085212468026741359) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G002082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082F01AtanH3_exact : hsum (-q11EdgeS005G002082F01AtanDown ^ 2) 3 3 = q11EdgeS005G002082F01AtanH3 := by
  have hBridge1 : q11EdgeS005G002082F01AtanDown = N3.frac (61205490979) (549755813888) := by simp only [q11EdgeS005G002082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (61205490979 : Int) * (61205490979 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3746112125980450378441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G002082F01AtanDown * q11EdgeS005G002082F01AtanDown) = N3.frac (3746112125980450378441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082F01AtanDown ^ 2) = (q11EdgeS005G002082F01AtanDown * q11EdgeS005G002082F01AtanDown) := pow_two q11EdgeS005G002082F01AtanDown
  have hBridge8 : (q11EdgeS005G002082F01AtanDown ^ 2) = N3.frac (3746112125980450378441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G002082F01AtanDown ^ 2)) = N3.frac (-3746112125980450378441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3746112125980450378441) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G002082F01AtanH3 = N3.frac (8956746627725585699473310121867085212468026741359) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ba2bb7177ffc8851
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G002082F01AtanH4 = N3.frac (3290830994806406177036015) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_da18c265d4c676a5
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3746112125980450378441 : Int) * (3290830994806406177036015 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-12327821894196586701712825794987995950436552615 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G002082F01AtanDown ^ 2)) * q11EdgeS005G002082F01AtanH4) = N3.frac (-12327821894196586701712825794987995950436552615) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-12327821894196586701712825794987995950436552615 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8956746627725585699473310121867085212468026741359 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G002082F01AtanDown ^ 2)) * q11EdgeS005G002082F01AtanH4)) = N3.frac (8956746627725585699473310121867085212468026741359) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8956746627725585699473310121867085212468026741359 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8956746627725585699473310121867085212468026741359 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G002082F01AtanDown ^ 2)) * q11EdgeS005G002082F01AtanH4)) = q11EdgeS005G002082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G002082F01AtanDown ^ 2) 3 2 q11EdgeS005G002082F01AtanH4 q11EdgeS005G002082F01AtanH3 q11EdgeS005G002082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_7a1e2328d26c7088 : q11EdgeS005G002082F01AtanH2 = N3.frac (18963875987546156201857756879214122053413482992472836227970252450488441917) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G002082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082F01AtanH2_exact : hsum (-q11EdgeS005G002082F01AtanDown ^ 2) 2 4 = q11EdgeS005G002082F01AtanH2 := by
  have hBridge1 : q11EdgeS005G002082F01AtanDown = N3.frac (61205490979) (549755813888) := by simp only [q11EdgeS005G002082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (61205490979 : Int) * (61205490979 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3746112125980450378441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G002082F01AtanDown * q11EdgeS005G002082F01AtanDown) = N3.frac (3746112125980450378441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082F01AtanDown ^ 2) = (q11EdgeS005G002082F01AtanDown * q11EdgeS005G002082F01AtanDown) := pow_two q11EdgeS005G002082F01AtanDown
  have hBridge8 : (q11EdgeS005G002082F01AtanDown ^ 2) = N3.frac (3746112125980450378441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G002082F01AtanDown ^ 2)) = N3.frac (-3746112125980450378441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3746112125980450378441) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G002082F01AtanH2 = N3.frac (18963875987546156201857756879214122053413482992472836227970252450488441917) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_7a1e2328d26c7088
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G002082F01AtanH3 = N3.frac (8956746627725585699473310121867085212468026741359) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ba2bb7177ffc8851
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3746112125980450378441 : Int) * (8956746627725585699473310121867085212468026741359 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-33552977151457323382277274203558500156198215676695060588052939576641319 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G002082F01AtanDown ^ 2)) * q11EdgeS005G002082F01AtanH3) = N3.frac (-33552977151457323382277274203558500156198215676695060588052939576641319) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-33552977151457323382277274203558500156198215676695060588052939576641319 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (18963875987546156201857756879214122053413482992472836227970252450488441917 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G002082F01AtanDown ^ 2)) * q11EdgeS005G002082F01AtanH3)) = N3.frac (18963875987546156201857756879214122053413482992472836227970252450488441917) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (18963875987546156201857756879214122053413482992472836227970252450488441917 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (18963875987546156201857756879214122053413482992472836227970252450488441917 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G002082F01AtanDown ^ 2)) * q11EdgeS005G002082F01AtanH3)) = q11EdgeS005G002082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G002082F01AtanDown ^ 2) 2 3 q11EdgeS005G002082F01AtanH3 q11EdgeS005G002082F01AtanH2 q11EdgeS005G002082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_86367e81f6aed407 : q11EdgeS005G002082F01AtanH1 = N3.frac (9565931953928757391672043226360566434540171790855779900466943592763443640022370712431091880659483) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G002082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082F01AtanH1_exact : hsum (-q11EdgeS005G002082F01AtanDown ^ 2) 1 5 = q11EdgeS005G002082F01AtanH1 := by
  have hBridge1 : q11EdgeS005G002082F01AtanDown = N3.frac (61205490979) (549755813888) := by simp only [q11EdgeS005G002082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (61205490979 : Int) * (61205490979 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3746112125980450378441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G002082F01AtanDown * q11EdgeS005G002082F01AtanDown) = N3.frac (3746112125980450378441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082F01AtanDown ^ 2) = (q11EdgeS005G002082F01AtanDown * q11EdgeS005G002082F01AtanDown) := pow_two q11EdgeS005G002082F01AtanDown
  have hBridge8 : (q11EdgeS005G002082F01AtanDown ^ 2) = N3.frac (3746112125980450378441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G002082F01AtanDown ^ 2)) = N3.frac (-3746112125980450378441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3746112125980450378441) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G002082F01AtanH1 = N3.frac (9565931953928757391672043226360566434540171790855779900466943592763443640022370712431091880659483) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_86367e81f6aed407
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G002082F01AtanH2 = N3.frac (18963875987546156201857756879214122053413482992472836227970252450488441917) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_7a1e2328d26c7088
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3746112125980450378441 : Int) * (18963875987546156201857756879214122053413482992472836227970252450488441917 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-71040805792536144133621112021592520014999003370524588942560536278211763402003644117819097511397 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G002082F01AtanDown ^ 2)) * q11EdgeS005G002082F01AtanH2) = N3.frac (-71040805792536144133621112021592520014999003370524588942560536278211763402003644117819097511397) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-71040805792536144133621112021592520014999003370524588942560536278211763402003644117819097511397 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9565931953928757391672043226360566434540171790855779900466943592763443640022370712431091880659483 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G002082F01AtanDown ^ 2)) * q11EdgeS005G002082F01AtanH2)) = N3.frac (9565931953928757391672043226360566434540171790855779900466943592763443640022370712431091880659483) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9565931953928757391672043226360566434540171790855779900466943592763443640022370712431091880659483 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9565931953928757391672043226360566434540171790855779900466943592763443640022370712431091880659483 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G002082F01AtanDown ^ 2)) * q11EdgeS005G002082F01AtanH2)) = q11EdgeS005G002082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G002082F01AtanDown ^ 2) 1 4 q11EdgeS005G002082F01AtanH2 q11EdgeS005G002082F01AtanH1 q11EdgeS005G002082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ee26227bb6c1effd : q11EdgeS005G002082F01AtanH0 = N3.frac (8701953840423523329059503612692636629029139096285245618386581332664324045412443968484294375223442291425219015614434110157) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G002082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082F01AtanH0_exact : hsum (-q11EdgeS005G002082F01AtanDown ^ 2) 0 6 = q11EdgeS005G002082F01AtanH0 := by
  have hBridge1 : q11EdgeS005G002082F01AtanDown = N3.frac (61205490979) (549755813888) := by simp only [q11EdgeS005G002082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (61205490979 : Int) * (61205490979 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3746112125980450378441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G002082F01AtanDown * q11EdgeS005G002082F01AtanDown) = N3.frac (3746112125980450378441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082F01AtanDown ^ 2) = (q11EdgeS005G002082F01AtanDown * q11EdgeS005G002082F01AtanDown) := pow_two q11EdgeS005G002082F01AtanDown
  have hBridge8 : (q11EdgeS005G002082F01AtanDown ^ 2) = N3.frac (3746112125980450378441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G002082F01AtanDown ^ 2)) = N3.frac (-3746112125980450378441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3746112125980450378441) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G002082F01AtanH0 = N3.frac (8701953840423523329059503612692636629029139096285245618386581332664324045412443968484294375223442291425219015614434110157) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ee26227bb6c1effd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G002082F01AtanH1 = N3.frac (9565931953928757391672043226360566434540171790855779900466943592763443640022370712431091880659483) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_86367e81f6aed407
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3746112125980450378441 : Int) * (9565931953928757391672043226360566434540171790855779900466943592763443640022370712431091880659483 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-35835053688916381055496319915211168385343884333171834697632212661207214634777456702933309459836601080058807516005406003 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G002082F01AtanDown ^ 2)) * q11EdgeS005G002082F01AtanH1) = N3.frac (-35835053688916381055496319915211168385343884333171834697632212661207214634777456702933309459836601080058807516005406003) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-35835053688916381055496319915211168385343884333171834697632212661207214634777456702933309459836601080058807516005406003 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8701953840423523329059503612692636629029139096285245618386581332664324045412443968484294375223442291425219015614434110157 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G002082F01AtanDown ^ 2)) * q11EdgeS005G002082F01AtanH1)) = N3.frac (8701953840423523329059503612692636629029139096285245618386581332664324045412443968484294375223442291425219015614434110157) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8701953840423523329059503612692636629029139096285245618386581332664324045412443968484294375223442291425219015614434110157 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8701953840423523329059503612692636629029139096285245618386581332664324045412443968484294375223442291425219015614434110157 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G002082F01AtanDown ^ 2)) * q11EdgeS005G002082F01AtanH1)) = q11EdgeS005G002082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G002082F01AtanDown ^ 2) 0 5 q11EdgeS005G002082F01AtanH1 q11EdgeS005G002082F01AtanH0 q11EdgeS005G002082F01AtanH1_exact hBridge33
theorem q11EdgeS005G002082F01AtanP0_exact : (q11EdgeS005G002082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G002082F01AtanP0 := by
  have hBridge1 : q11EdgeS005G002082F01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G002082F01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G002082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_bebd872de80dfe9c : q11EdgeS005G002082F01AtanP1 = N3.frac (3746112125980450378441) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G002082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082F01AtanP1_exact : (q11EdgeS005G002082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G002082F01AtanP1 := by
  have hBridge1 : q11EdgeS005G002082F01AtanP1 = N3.frac (3746112125980450378441) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_bebd872de80dfe9c
  have hBridge2 : q11EdgeS005G002082F01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G002082F01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G002082F01AtanDown = N3.frac (61205490979) (549755813888) := by simp only [q11EdgeS005G002082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (61205490979 : Int) * (61205490979 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3746112125980450378441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G002082F01AtanDown * q11EdgeS005G002082F01AtanDown) = N3.frac (3746112125980450378441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082F01AtanDown ^ 2) = (q11EdgeS005G002082F01AtanDown * q11EdgeS005G002082F01AtanDown) := pow_two q11EdgeS005G002082F01AtanDown
  have hBridge10 : (q11EdgeS005G002082F01AtanDown ^ 2) = N3.frac (3746112125980450378441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3746112125980450378441 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3746112125980450378441 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G002082F01AtanP0 * (q11EdgeS005G002082F01AtanDown ^ 2)) = N3.frac (3746112125980450378441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3746112125980450378441 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (3746112125980450378441 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G002082F01AtanP0 * (q11EdgeS005G002082F01AtanDown ^ 2)) = q11EdgeS005G002082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082F01AtanDown ^ 2) 0 q11EdgeS005G002082F01AtanP0 q11EdgeS005G002082F01AtanP1 q11EdgeS005G002082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f51ffb3aa8ecf58a : q11EdgeS005G002082F01AtanP2 = N3.frac (14033356060417769727238620338835100117590481) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G002082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082F01AtanP2_exact : (q11EdgeS005G002082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G002082F01AtanP2 := by
  have hBridge1 : q11EdgeS005G002082F01AtanP2 = N3.frac (14033356060417769727238620338835100117590481) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f51ffb3aa8ecf58a
  have hBridge2 : q11EdgeS005G002082F01AtanP1 = N3.frac (3746112125980450378441) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_bebd872de80dfe9c
  have hBridge3 : q11EdgeS005G002082F01AtanDown = N3.frac (61205490979) (549755813888) := by simp only [q11EdgeS005G002082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (61205490979 : Int) * (61205490979 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3746112125980450378441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G002082F01AtanDown * q11EdgeS005G002082F01AtanDown) = N3.frac (3746112125980450378441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082F01AtanDown ^ 2) = (q11EdgeS005G002082F01AtanDown * q11EdgeS005G002082F01AtanDown) := pow_two q11EdgeS005G002082F01AtanDown
  have hBridge10 : (q11EdgeS005G002082F01AtanDown ^ 2) = N3.frac (3746112125980450378441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3746112125980450378441 : Int) * (3746112125980450378441 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (14033356060417769727238620338835100117590481 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G002082F01AtanP1 * (q11EdgeS005G002082F01AtanDown ^ 2)) = N3.frac (14033356060417769727238620338835100117590481) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14033356060417769727238620338835100117590481 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (14033356060417769727238620338835100117590481 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G002082F01AtanP1 * (q11EdgeS005G002082F01AtanDown ^ 2)) = q11EdgeS005G002082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082F01AtanDown ^ 2) 1 q11EdgeS005G002082F01AtanP1 q11EdgeS005G002082F01AtanP2 q11EdgeS005G002082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_00c14d48b2748f0c : q11EdgeS005G002082F01AtanP3 = N3.frac (52570525306132249000900441609214075583216220218067835697509220121) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G002082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082F01AtanP3_exact : (q11EdgeS005G002082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G002082F01AtanP3 := by
  have hBridge1 : q11EdgeS005G002082F01AtanP3 = N3.frac (52570525306132249000900441609214075583216220218067835697509220121) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_00c14d48b2748f0c
  have hBridge2 : q11EdgeS005G002082F01AtanP2 = N3.frac (14033356060417769727238620338835100117590481) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f51ffb3aa8ecf58a
  have hBridge3 : q11EdgeS005G002082F01AtanDown = N3.frac (61205490979) (549755813888) := by simp only [q11EdgeS005G002082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (61205490979 : Int) * (61205490979 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3746112125980450378441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G002082F01AtanDown * q11EdgeS005G002082F01AtanDown) = N3.frac (3746112125980450378441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082F01AtanDown ^ 2) = (q11EdgeS005G002082F01AtanDown * q11EdgeS005G002082F01AtanDown) := pow_two q11EdgeS005G002082F01AtanDown
  have hBridge10 : (q11EdgeS005G002082F01AtanDown ^ 2) = N3.frac (3746112125980450378441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14033356060417769727238620338835100117590481 : Int) * (3746112125980450378441 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (52570525306132249000900441609214075583216220218067835697509220121 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G002082F01AtanP2 * (q11EdgeS005G002082F01AtanDown ^ 2)) = N3.frac (52570525306132249000900441609214075583216220218067835697509220121) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (52570525306132249000900441609214075583216220218067835697509220121 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (52570525306132249000900441609214075583216220218067835697509220121 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G002082F01AtanP2 * (q11EdgeS005G002082F01AtanDown ^ 2)) = q11EdgeS005G002082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082F01AtanDown ^ 2) 2 q11EdgeS005G002082F01AtanP2 q11EdgeS005G002082F01AtanP3 q11EdgeS005G002082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b98962b9735303ff : q11EdgeS005G002082F01AtanP4 = N3.frac (196935082318464146267031811141058642388470692493722384279681326850004791193721221811361) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G002082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082F01AtanP4_exact : (q11EdgeS005G002082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G002082F01AtanP4 := by
  have hBridge1 : q11EdgeS005G002082F01AtanP4 = N3.frac (196935082318464146267031811141058642388470692493722384279681326850004791193721221811361) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b98962b9735303ff
  have hBridge2 : q11EdgeS005G002082F01AtanP3 = N3.frac (52570525306132249000900441609214075583216220218067835697509220121) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_00c14d48b2748f0c
  have hBridge3 : q11EdgeS005G002082F01AtanDown = N3.frac (61205490979) (549755813888) := by simp only [q11EdgeS005G002082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (61205490979 : Int) * (61205490979 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3746112125980450378441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G002082F01AtanDown * q11EdgeS005G002082F01AtanDown) = N3.frac (3746112125980450378441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082F01AtanDown ^ 2) = (q11EdgeS005G002082F01AtanDown * q11EdgeS005G002082F01AtanDown) := pow_two q11EdgeS005G002082F01AtanDown
  have hBridge10 : (q11EdgeS005G002082F01AtanDown ^ 2) = N3.frac (3746112125980450378441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (52570525306132249000900441609214075583216220218067835697509220121 : Int) * (3746112125980450378441 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (196935082318464146267031811141058642388470692493722384279681326850004791193721221811361 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G002082F01AtanP3 * (q11EdgeS005G002082F01AtanDown ^ 2)) = N3.frac (196935082318464146267031811141058642388470692493722384279681326850004791193721221811361) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (196935082318464146267031811141058642388470692493722384279681326850004791193721221811361 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (196935082318464146267031811141058642388470692493722384279681326850004791193721221811361 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G002082F01AtanP3 * (q11EdgeS005G002082F01AtanDown ^ 2)) = q11EdgeS005G002082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082F01AtanDown ^ 2) 3 q11EdgeS005G002082F01AtanP3 q11EdgeS005G002082F01AtanP4 q11EdgeS005G002082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_0affa28e68a3ebb4 : q11EdgeS005G002082F01AtanP5 = N3.frac (737740899904156725696149015365631182262525607321029684724731059332697390695860504865901060920126795963268201) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G002082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082F01AtanP5_exact : (q11EdgeS005G002082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G002082F01AtanP5 := by
  have hBridge1 : q11EdgeS005G002082F01AtanP5 = N3.frac (737740899904156725696149015365631182262525607321029684724731059332697390695860504865901060920126795963268201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_0affa28e68a3ebb4
  have hBridge2 : q11EdgeS005G002082F01AtanP4 = N3.frac (196935082318464146267031811141058642388470692493722384279681326850004791193721221811361) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b98962b9735303ff
  have hBridge3 : q11EdgeS005G002082F01AtanDown = N3.frac (61205490979) (549755813888) := by simp only [q11EdgeS005G002082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (61205490979 : Int) * (61205490979 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3746112125980450378441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G002082F01AtanDown * q11EdgeS005G002082F01AtanDown) = N3.frac (3746112125980450378441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082F01AtanDown ^ 2) = (q11EdgeS005G002082F01AtanDown * q11EdgeS005G002082F01AtanDown) := pow_two q11EdgeS005G002082F01AtanDown
  have hBridge10 : (q11EdgeS005G002082F01AtanDown ^ 2) = N3.frac (3746112125980450378441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (196935082318464146267031811141058642388470692493722384279681326850004791193721221811361 : Int) * (3746112125980450378441 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (737740899904156725696149015365631182262525607321029684724731059332697390695860504865901060920126795963268201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G002082F01AtanP4 * (q11EdgeS005G002082F01AtanDown ^ 2)) = N3.frac (737740899904156725696149015365631182262525607321029684724731059332697390695860504865901060920126795963268201) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (737740899904156725696149015365631182262525607321029684724731059332697390695860504865901060920126795963268201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (737740899904156725696149015365631182262525607321029684724731059332697390695860504865901060920126795963268201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G002082F01AtanP4 * (q11EdgeS005G002082F01AtanDown ^ 2)) = q11EdgeS005G002082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082F01AtanDown ^ 2) 4 q11EdgeS005G002082F01AtanP4 q11EdgeS005G002082F01AtanP5 q11EdgeS005G002082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e6e58f8af276373a : q11EdgeS005G002082F01AtanP6 = N3.frac (2763660130962691192533077254605767011443294727342421547742599223296469588276315206219863127691168664031001775168928223805631254641) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G002082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082F01AtanP6_exact : (q11EdgeS005G002082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G002082F01AtanP6 := by
  have hBridge1 : q11EdgeS005G002082F01AtanP6 = N3.frac (2763660130962691192533077254605767011443294727342421547742599223296469588276315206219863127691168664031001775168928223805631254641) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_e6e58f8af276373a
  have hBridge2 : q11EdgeS005G002082F01AtanP5 = N3.frac (737740899904156725696149015365631182262525607321029684724731059332697390695860504865901060920126795963268201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_0affa28e68a3ebb4
  have hBridge3 : q11EdgeS005G002082F01AtanDown = N3.frac (61205490979) (549755813888) := by simp only [q11EdgeS005G002082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (61205490979 : Int) * (61205490979 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3746112125980450378441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G002082F01AtanDown * q11EdgeS005G002082F01AtanDown) = N3.frac (3746112125980450378441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082F01AtanDown ^ 2) = (q11EdgeS005G002082F01AtanDown * q11EdgeS005G002082F01AtanDown) := pow_two q11EdgeS005G002082F01AtanDown
  have hBridge10 : (q11EdgeS005G002082F01AtanDown ^ 2) = N3.frac (3746112125980450378441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (737740899904156725696149015365631182262525607321029684724731059332697390695860504865901060920126795963268201 : Int) * (3746112125980450378441 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (2763660130962691192533077254605767011443294727342421547742599223296469588276315206219863127691168664031001775168928223805631254641 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G002082F01AtanP5 * (q11EdgeS005G002082F01AtanDown ^ 2)) = N3.frac (2763660130962691192533077254605767011443294727342421547742599223296469588276315206219863127691168664031001775168928223805631254641) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2763660130962691192533077254605767011443294727342421547742599223296469588276315206219863127691168664031001775168928223805631254641 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (2763660130962691192533077254605767011443294727342421547742599223296469588276315206219863127691168664031001775168928223805631254641 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G002082F01AtanP5 * (q11EdgeS005G002082F01AtanDown ^ 2)) = q11EdgeS005G002082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082F01AtanDown ^ 2) 5 q11EdgeS005G002082F01AtanP5 q11EdgeS005G002082F01AtanP6 q11EdgeS005G002082F01AtanP5_exact hBridge19
def q11EdgeS005G002082F01AtanSeries : QI := ⟨((2092619054278942784019805459268667613879219408334064657247138107033448464249252275165544110494705923093316592336596009028134802479628637463176278422026628981 : Rat) / (45045 * 2 ^ 507)), ((2092619054297280426889749084648451754944011904846358027581523072291973467926730898938803482448272530374029175066516905756852525259293152756191896826150736011 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS005G002082F01AtanShifted : QI := ⟨((640510996407217288231591597236977377910826464012709291734637817548082633488831412357678391649999369630336036130200062446502779282113208324164982954141918244678896638845797 : Rat) / (4295825958251953125 * 2 ^ 507)), ((640510996408966102138040990952125412861243695931526312771754270465688179120116220311540324475992243776210070007093955405619363639891295635247806457858207322218561763974299 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS005G002082F01AtanPositive : QI := ⟨((2186805041000762527009049906004099984713149958112898315876656658083215282084070993141658643749091661434565909728972096158129319887908032417377165707500062226546687226766181 : Rat) / (4295825958251953125 * 2 ^ 507)), ((2186805041002511340924498926179982987347572569053541460193289629614346819746744647511285368253493261491372371664265668851063146108877400453472818271342657916030150174481563 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS005G002082F01AtanValue : QI := ⟨((166980372793 : Rat) / 137438953472), ((667921491173 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_870e91adc1496645 : q11EdgeS005G002082F01AtanSeries.lo = N3.frac (2092619054278942784019805459268667613879219408334064657247138107033448464249252275165544110494705923093316592336596009028134802479628637463176278422026628981) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G002082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_805d16e5c9f21a66 : q11EdgeS005G002082F01AtanSeries.hi = N3.frac (2092619054297280426889749084648451754944011904846358027581523072291973467926730898938803482448272530374029175066516905756852525259293152756191896826150736011) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G002082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082F01AtanSeries_exact : atser q11EdgeS005G002082F01AtanRatio = q11EdgeS005G002082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G002082F01AtanRatio q11EdgeS005G002082F01AtanDown q11EdgeS005G002082F01AtanUp q11EdgeS005G002082F01AtanH0 q11EdgeS005G002082F01AtanP6 q11EdgeS005G002082F01AtanSeries
    q11EdgeS005G002082F01AtanDown_exact q11EdgeS005G002082F01AtanUp_exact q11EdgeS005G002082F01AtanH0_exact q11EdgeS005G002082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G002082F01AtanDown = N3.frac (61205490979) (549755813888) := by simp only [q11EdgeS005G002082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G002082F01AtanUp = N3.frac (122410981959) (1099511627776) := by simp only [q11EdgeS005G002082F01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G002082F01AtanH0 = N3.frac (8701953840423523329059503612692636629029139096285245618386581332664324045412443968484294375223442291425219015614434110157) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ee26227bb6c1effd
  have hBridge7 : q11EdgeS005G002082F01AtanP6 = N3.frac (2763660130962691192533077254605767011443294727342421547742599223296469588276315206219863127691168664031001775168928223805631254641) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_e6e58f8af276373a
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 549755813888 ≤ (61205490979 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G002082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (61205490979 : Int) * (8701953840423523329059503612692636629029139096285245618386581332664324045412443968484294375223442291425219015614434110157 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (532607357279716362656147496920877081097767942485822813106959180291036083396624125647408439685918838277153331513288507071404155773703 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G002082F01AtanDown * q11EdgeS005G002082F01AtanH0) = N3.frac (532607357279716362656147496920877081097767942485822813106959180291036083396624125647408439685918838277153331513288507071404155773703) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (61205490979 : Int) * (2763660130962691192533077254605767011443294727342421547742599223296469588276315206219863127691168664031001775168928223805631254641 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (169151175214658954370146012065883359020268365204394846684374874575484476027793854513650357352516548764316960926434822603234056805330177383539 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G002082F01AtanDown * q11EdgeS005G002082F01AtanP6) = N3.frac (169151175214658954370146012065883359020268365204394846684374874575484476027793854513650357352516548764316960926434822603234056805330177383539) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (169151175214658954370146012065883359020268365204394846684374874575484476027793854513650357352516548764316960926434822603234056805330177383539 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (169151175214658954370146012065883359020268365204394846684374874575484476027793854513650357352516548764316960926434822603234056805330177383539 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G002082F01AtanDown * q11EdgeS005G002082F01AtanP6) / (13 : Rat)) = N3.frac (169151175214658954370146012065883359020268365204394846684374874575484476027793854513650357352516548764316960926434822603234056805330177383539) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((532607357279716362656147496920877081097767942485822813106959180291036083396624125647408439685918838277153331513288507071404155773703 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (169151175214658954370146012065883359020268365204394846684374874575484476027793854513650357352516548764316960926434822603234056805330177383539 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (2092619054278942784019805459268667613879219408334064657247138107033448464249252275165544110494705923093316592336596009028134802479628637463176278422026628981 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G002082F01AtanDown * q11EdgeS005G002082F01AtanH0) - ((q11EdgeS005G002082F01AtanDown * q11EdgeS005G002082F01AtanP6) / (13 : Rat))) = N3.frac (2092619054278942784019805459268667613879219408334064657247138107033448464249252275165544110494705923093316592336596009028134802479628637463176278422026628981) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((532607357279716362656147496920877081097767942485822813106959180291036083396624125647408439685918838277153331513288507071404155773703 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (169151175214658954370146012065883359020268365204394846684374874575484476027793854513650357352516548764316960926434822603234056805330177383539 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (2092619054280115001664043045822452725742835980012075117018004563320971182130060382584416721906485520069769532019532725567354995800269049476837216551294554251 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G002082F01AtanDown * q11EdgeS005G002082F01AtanH0) + ((q11EdgeS005G002082F01AtanDown * q11EdgeS005G002082F01AtanP6) / (13 : Rat))) = N3.frac (2092619054280115001664043045822452725742835980012075117018004563320971182130060382584416721906485520069769532019532725567354995800269049476837216551294554251) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((122410981959 : Int) * 549755813888 - (61205490979 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge43 : (q11EdgeS005G002082F01AtanUp - q11EdgeS005G002082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((2092619054280115001664043045822452725742835980012075117018004563320971182130060382584416721906485520069769532019532725567354995800269049476837216551294554251 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (2092619054297280426889749084648451754944011904846358027581523072291973467926730898938803482448272530374029175066516905756852525259293152756191896826150736011 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G002082F01AtanDown * q11EdgeS005G002082F01AtanH0) + ((q11EdgeS005G002082F01AtanDown * q11EdgeS005G002082F01AtanP6) / (13 : Rat))) + (q11EdgeS005G002082F01AtanUp - q11EdgeS005G002082F01AtanDown)) = N3.frac (2092619054297280426889749084648451754944011904846358027581523072291973467926730898938803482448272530374029175066516905756852525259293152756191896826150736011) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G002082F01AtanSeries.lo = N3.frac (2092619054278942784019805459268667613879219408334064657247138107033448464249252275165544110494705923093316592336596009028134802479628637463176278422026628981) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_870e91adc1496645
  have hBridge52 : q11EdgeS005G002082F01AtanSeries.hi = N3.frac (2092619054297280426889749084648451754944011904846358027581523072291973467926730898938803482448272530374029175066516905756852525259293152756191896826150736011) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_805d16e5c9f21a66
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (2092619054278942784019805459268667613879219408334064657247138107033448464249252275165544110494705923093316592336596009028134802479628637463176278422026628981 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (2092619054278942784019805459268667613879219408334064657247138107033448464249252275165544110494705923093316592336596009028134802479628637463176278422026628981 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G002082F01AtanDown * q11EdgeS005G002082F01AtanH0) - ((q11EdgeS005G002082F01AtanDown * q11EdgeS005G002082F01AtanP6) / (13 : Rat))) = q11EdgeS005G002082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (2092619054297280426889749084648451754944011904846358027581523072291973467926730898938803482448272530374029175066516905756852525259293152756191896826150736011 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (2092619054297280426889749084648451754944011904846358027581523072291973467926730898938803482448272530374029175066516905756852525259293152756191896826150736011 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G002082F01AtanDown * q11EdgeS005G002082F01AtanH0) + ((q11EdgeS005G002082F01AtanDown * q11EdgeS005G002082F01AtanP6) / (13 : Rat))) + (q11EdgeS005G002082F01AtanUp - q11EdgeS005G002082F01AtanDown)) = q11EdgeS005G002082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_3b64c788bc1c1531 : q11EdgeS005G002082F01AtanShifted.lo = N3.frac (640510996407217288231591597236977377910826464012709291734637817548082633488831412357678391649999369630336036130200062446502779282113208324164982954141918244678896638845797) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G002082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d13319b11623b4be : q11EdgeS005G002082F01AtanShifted.hi = N3.frac (640510996408966102138040990952125412861243695931526312771754270465688179120116220311540324475992243776210070007093955405619363639891295635247806457858207322218561763974299) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G002082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082F01AtanShifted_exact : atanS q11EdgeS005G002082F01AtanReduced = q11EdgeS005G002082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G002082F01AtanReduced q11EdgeS005G002082F01AtanRatio q11EdgeS005G002082F01AtanIndex q11EdgeS005G002082F01AtanSeries q11EdgeS005G002082F01AtanShifted
    q11EdgeS005G002082F01AtanIndex_exact q11EdgeS005G002082F01AtanRatio_exact q11EdgeS005G002082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G002082F01AtanSeries.lo = N3.frac (2092619054278942784019805459268667613879219408334064657247138107033448464249252275165544110494705923093316592336596009028134802479628637463176278422026628981) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_870e91adc1496645
  have hBridge9 : q11EdgeS005G002082F01AtanSeries.hi = N3.frac (2092619054297280426889749084648451754944011904846358027581523072291973467926730898938803482448272530374029175066516905756852525259293152756191896826150736011) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_805d16e5c9f21a66
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (2092619054278942784019805459268667613879219408334064657247138107033448464249252275165544110494705923093316592336596009028134802479628637463176278422026628981 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (640510996407217288231591597236977377910826464012709291734637817548082633488831412357678391649999369630336036130200062446502779282113208324164982954141918244678896638845797 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G002082F01AtanSeries.lo) = N3.frac (640510996407217288231591597236977377910826464012709291734637817548082633488831412357678391649999369630336036130200062446502779282113208324164982954141918244678896638845797) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (2092619054297280426889749084648451754944011904846358027581523072291973467926730898938803482448272530374029175066516905756852525259293152756191896826150736011 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (640510996408966102138040990952125412861243695931526312771754270465688179120116220311540324475992243776210070007093955405619363639891295635247806457858207322218561763974299 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G002082F01AtanSeries.hi) = N3.frac (640510996408966102138040990952125412861243695931526312771754270465688179120116220311540324475992243776210070007093955405619363639891295635247806457858207322218561763974299) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G002082F01AtanShifted.lo = N3.frac (640510996407217288231591597236977377910826464012709291734637817548082633488831412357678391649999369630336036130200062446502779282113208324164982954141918244678896638845797) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3b64c788bc1c1531
  have hBridge21 : q11EdgeS005G002082F01AtanShifted.hi = N3.frac (640510996408966102138040990952125412861243695931526312771754270465688179120116220311540324475992243776210070007093955405619363639891295635247806457858207322218561763974299) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d13319b11623b4be
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (640510996407217288231591597236977377910826464012709291734637817548082633488831412357678391649999369630336036130200062446502779282113208324164982954141918244678896638845797 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (640510996407217288231591597236977377910826464012709291734637817548082633488831412357678391649999369630336036130200062446502779282113208324164982954141918244678896638845797 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G002082F01AtanSeries.lo) = q11EdgeS005G002082F01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (640510996408966102138040990952125412861243695931526312771754270465688179120116220311540324475992243776210070007093955405619363639891295635247806457858207322218561763974299 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (640510996408966102138040990952125412861243695931526312771754270465688179120116220311540324475992243776210070007093955405619363639891295635247806457858207322218561763974299 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G002082F01AtanSeries.hi) = q11EdgeS005G002082F01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G002082F01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_a7dbcf15acdee547 : q11EdgeS005G002082F01AtanPositive.lo = N3.frac (2186805041000762527009049906004099984713149958112898315876656658083215282084070993141658643749091661434565909728972096158129319887908032417377165707500062226546687226766181) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G002082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0c12b47de496e114 : q11EdgeS005G002082F01AtanPositive.hi = N3.frac (2186805041002511340924498926179982987347572569053541460193289629614346819746744647511285368253493261491372371664265668851063146108877400453472818271342657916030150174481563) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G002082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082F01AtanPositive_exact : atanP q11EdgeS005G002082F01AtanMagnitude = q11EdgeS005G002082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G002082F01AtanMagnitude q11EdgeS005G002082F01AtanReduced q11EdgeS005G002082F01AtanShifted q11EdgeS005G002082F01AtanPositive
    q11EdgeS005G002082F01AtanReduced_exact q11EdgeS005G002082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G002082F01AtanMagnitude = N3.frac (1464933002898847729229) (544481961637500000000) := by simp only [q11EdgeS005G002082F01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (544481961637500000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 544481961637500000000 < (1464933002898847729229 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G002082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hInt9 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (2 : Int) := by decide +kernel
  have hBridge14 : ((1 : Rat) / (2 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt9 hInt12 hInt10 hInt11 hInt13)
  have hInt15 : 0 < (1 : Int) := by decide +kernel
  have hInt16 : 0 < (2 : Int) := by decide +kernel
  have hInt17 : (0 : Int) * 2 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge18 : (0 : Rat) ≤ ((1 : Rat) / (2 : Rat)) := by simpa only [hBridge1, hBridge14] using N3.le hInt15 hInt16 hInt17
  have hInt19 : (10 : Nat) ^ 20 = 100000000000000000000 := by decide +kernel
  have hBridge20 : (10 : Rat) ^ 20 = 100000000000000000000 := by exact_mod_cast hInt19
  have hBridge21 : PI.lo = N3.frac (314159265358979323846) (100000000000000000000) := by simp only [PI, hBridge20, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : PI.hi = N3.frac (314159265358979323847) (100000000000000000000) := by simp only [PI, hBridge20, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge23 : q11EdgeS005G002082F01AtanShifted.lo = N3.frac (640510996407217288231591597236977377910826464012709291734637817548082633488831412357678391649999369630336036130200062446502779282113208324164982954141918244678896638845797) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3b64c788bc1c1531
  have hBridge24 : q11EdgeS005G002082F01AtanShifted.hi = N3.frac (640510996408966102138040990952125412861243695931526312771754270465688179120116220311540324475992243776210070007093955405619363639891295635247806457858207322218561763974299) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d13319b11623b4be
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (640510996408966102138040990952125412861243695931526312771754270465688179120116220311540324475992243776210070007093955405619363639891295635247806457858207322218561763974299 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2186805041000762527009049906004099984713149958112898315876656658083215282084070993141658643749091661434565909728972096158129319887908032417377165707500062226546687226766181 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G002082F01AtanShifted.hi) = N3.frac (2186805041000762527009049906004099984713149958112898315876656658083215282084070993141658643749091661434565909728972096158129319887908032417377165707500062226546687226766181) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (640510996407217288231591597236977377910826464012709291734637817548082633488831412357678391649999369630336036130200062446502779282113208324164982954141918244678896638845797 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2186805041002511340924498926179982987347572569053541460193289629614346819746744647511285368253493261491372371664265668851063146108877400453472818271342657916030150174481563 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G002082F01AtanShifted.lo) = N3.frac (2186805041002511340924498926179982987347572569053541460193289629614346819746744647511285368253493261491372371664265668851063146108877400453472818271342657916030150174481563) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G002082F01AtanPositive.lo = N3.frac (2186805041000762527009049906004099984713149958112898315876656658083215282084070993141658643749091661434565909728972096158129319887908032417377165707500062226546687226766181) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a7dbcf15acdee547
  have hBridge46 : q11EdgeS005G002082F01AtanPositive.hi = N3.frac (2186805041002511340924498926179982987347572569053541460193289629614346819746744647511285368253493261491372371664265668851063146108877400453472818271342657916030150174481563) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0c12b47de496e114
  have hInt47 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (2186805041000762527009049906004099984713149958112898315876656658083215282084070993141658643749091661434565909728972096158129319887908032417377165707500062226546687226766181 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2186805041000762527009049906004099984713149958112898315876656658083215282084070993141658643749091661434565909728972096158129319887908032417377165707500062226546687226766181 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G002082F01AtanShifted.hi) = q11EdgeS005G002082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (2186805041002511340924498926179982987347572569053541460193289629614346819746744647511285368253493261491372371664265668851063146108877400453472818271342657916030150174481563 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2186805041002511340924498926179982987347572569053541460193289629614346819746744647511285368253493261491372371664265668851063146108877400453472818271342657916030150174481563 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G002082F01AtanShifted.lo) = q11EdgeS005G002082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G002082F01AtanValue_exact : atanI q11EdgeS005G002082F01AtanArgument = q11EdgeS005G002082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G002082F01AtanArgument q11EdgeS005G002082F01AtanMagnitude q11EdgeS005G002082F01AtanPositive q11EdgeS005G002082F01AtanValue
    q11EdgeS005G002082F01AtanMagnitude_exact q11EdgeS005G002082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G002082F01AtanArgument = N3.frac (1464933002898847729229) (544481961637500000000) := by simp only [q11EdgeS005G002082F01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (544481961637500000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 544481961637500000000 ≤ (1464933002898847729229 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G002082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G002082F01AtanPositive.lo = N3.frac (2186805041000762527009049906004099984713149958112898315876656658083215282084070993141658643749091661434565909728972096158129319887908032417377165707500062226546687226766181) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a7dbcf15acdee547
  have hBridge10 : q11EdgeS005G002082F01AtanPositive.hi = N3.frac (2186805041002511340924498926179982987347572569053541460193289629614346819746744647511285368253493261491372371664265668851063146108877400453472818271342657916030150174481563) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0c12b47de496e114
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1335842982344 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (2186805041000762527009049906004099984713149958112898315876656658083215282084070993141658643749091661434565909728972096158129319887908032417377165707500062226546687226766181 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1475497095302006862927371778381796656149217916380695295141444204618752739281465266333544873971758323298848226495538537106387016861908847940443261122294951962030907857043456 rfl
  have hInt13 : (2186805041000762527009049906004099984713149958112898315876656658083215282084070993141658643749091661434565909728972096158129319887908032417377165707500062226546687226766181 : Int) * 1099511627776 < ((1335842982344 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 324428196844986673873704025983427999754085806324503111136325078534205596400279915852940737708177623464600146142717607896178795163352474448316303395081048037969092142956543 rfl
  have hBridge14 : (rdn q11EdgeS005G002082F01AtanPositive.lo) = N3.frac (1335842982344) 1099511627776 := root129_rdn_cert (1335842982344 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1335842982346 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (2186805041002511340924498926179982987347572569053541460193289629614346819746744647511285368253493261491372371664265668851063146108877400453472818271342657916030150174481563 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1598413038007685533655682018721073205492404317591498568609978956121954515818415117492769417570029407205419149895537473373761718838202799659203844593922342237953751030693887 rfl
  have hInt17 : (2186805041002511340924498926179982987347572569053541460193289629614346819746744647511285368253493261491372371664265668851063146108877400453472818271342657916030150174481563 : Int) * 1099511627776 ≤ (1335842982346 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 201512254139308003145393785644151450410899405113699837667790327031003819863330064693716194109906539558029222742718671628804093187058522729555719923453657762046248969306112 rfl
  have hBridge18 : (rup q11EdgeS005G002082F01AtanPositive.hi) = N3.frac (1335842982346) 1099511627776 := root129_rup_cert (1335842982346 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G002082F01AtanValue.lo = N3.frac (166980372793) (137438953472) := by simp only [q11EdgeS005G002082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G002082F01AtanValue.hi = N3.frac (667921491173) (549755813888) := by simp only [q11EdgeS005G002082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1335842982344 : Int) * 137438953472 = (166980372793 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G002082F01AtanPositive.lo) = q11EdgeS005G002082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1335842982346 : Int) * 549755813888 = (667921491173 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G002082F01AtanPositive.hi) = q11EdgeS005G002082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G002082F01 : EV := ⟨⟨((1973398136871 : Rat) / 1099511627776), ((123337383555 : Rat) / 68719476736)⟩, ⟨((2535336722649 : Rat) / 2199023255552), ((2535336722653 : Rat) / 2199023255552)⟩, ⟨((166980372793 : Rat) / 137438953472), ((667921491173 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G002082F01AtU_exact : edge q11EdgeS005G002082F01U q11EdgeS005G002082Y = q11EdgeS005G002082F01 := by
  refine q11Edge082_exact q11EdgeS005G002082F01U q11EdgeS005G002082Y q11EdgeS005G002082F01LogArgument q11EdgeS005G002082F01AtanArgument q11EdgeS005G002082F01LogValue q11EdgeS005G002082F01AtanValue q11EdgeS005G002082F01
    q11EdgeS005G002082F01LogArgument_exact q11EdgeS005G002082F01AtanArgument_exact q11EdgeS005G002082F01LogValue_exact q11EdgeS005G002082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G002082F01U = N3.frac (1464933002898847729229) (493403098902687605000) := by simp only [q11EdgeS005G002082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G002082Y = N3.frac (108896392327500000) (98680619780537521) := by simp only [q11EdgeS005G002082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (2 : Int) := by decide +kernel
  have hBridge11 : ((1 : Rat) / (2 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : 0 < (1 : Int) := by decide +kernel
  have hInt13 : 0 < (2 : Int) := by decide +kernel
  have hInt14 : (0 : Int) * 2 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) ≤ ((1 : Rat) / (2 : Rat)) := by simpa only [hBridge1, hBridge11] using N3.le hInt12 hInt13 hInt14
  have hInt16 : 0 < (1 : Int) := by decide +kernel
  have hInt17 : 0 < (493403098902687605000 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 493403098902687605000 ≤ (1464933002898847729229 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G002082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (98680619780537521 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 98680619780537521 ≤ (108896392327500000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G002082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G002082F01LogValue.lo = N3.frac (2535336722649) (1099511627776) := by simp only [q11EdgeS005G002082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G002082F01LogValue.hi = N3.frac (2535336722653) (1099511627776) := by simp only [q11EdgeS005G002082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (2535336722649 : Int) * (2199023255552 : Int) = (2535336722649 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082F01LogValue.lo) = N3.frac (2535336722649) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (2535336722653 : Int) * (2199023255552 : Int) = (2535336722653 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082F01LogValue.hi) = N3.frac (2535336722653) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G002082F01AtanValue.lo = N3.frac (166980372793) (137438953472) := by simp only [q11EdgeS005G002082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G002082F01AtanValue.hi = N3.frac (667921491173) (549755813888) := by simp only [q11EdgeS005G002082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((2535336722649 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (336313467097 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082F01LogValue.lo) - (1 : Rat)) = N3.frac (336313467097) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (493403098902687605000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1085004888848433535989537832960000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (1464933002898847729229 : Int) * (336313467097 : Int) * (1085004888848433535989537832960000 : Int) = (492676697269731031403270456678213 : Int) * 493403098902687605000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G002082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082F01LogValue.lo) - (1 : Rat))) = N3.frac (492676697269731031403270456678213) (1085004888848433535989537832960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (98680619780537521 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (423830034706419349995913216 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (108896392327500000 : Int) * (166980372793 : Int) * (423830034706419349995913216 : Int) = (568236255833085467053359375 : Int) * 98680619780537521 * 137438953472 := by decide +kernel
  have hBridge52 : (q11EdgeS005G002082Y * q11EdgeS005G002082F01AtanValue.lo) = N3.frac (568236255833085467053359375) (423830034706419349995913216) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1085004888848433535989537832960000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (423830034706419349995913216 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (1085004888848433535989537832960000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((492676697269731031403270456678213 : Int) * 423830034706419349995913216 + (568236255833085467053359375 : Int) * 1085004888848433535989537832960000) * (1085004888848433535989537832960000 : Int) = (1947361512202429827059870456678213 : Int) * 1085004888848433535989537832960000 * 423830034706419349995913216 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G002082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G002082Y * q11EdgeS005G002082F01AtanValue.lo)) = N3.frac (1947361512202429827059870456678213) (1085004888848433535989537832960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((2535336722653 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (336313467101 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082F01LogValue.hi) - (1 : Rat)) = N3.frac (336313467101) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (493403098902687605000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (1085004888848433535989537832960000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (1464933002898847729229 : Int) * (336313467101 : Int) * (1085004888848433535989537832960000 : Int) = (492676697275590763414865847595129 : Int) * 493403098902687605000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G002082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082F01LogValue.hi) - (1 : Rat))) = N3.frac (492676697275590763414865847595129) (1085004888848433535989537832960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (98680619780537521 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (1695320138825677399983652864 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (108896392327500000 : Int) * (667921491173 : Int) * (1695320138825677399983652864 : Int) = (2272945023335744880473671875 : Int) * 98680619780537521 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G002082Y * q11EdgeS005G002082F01AtanValue.hi) = N3.frac (2272945023335744880473671875) (1695320138825677399983652864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1085004888848433535989537832960000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1695320138825677399983652864 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1085004888848433535989537832960000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((492676697275590763414865847595129 : Int) * 1695320138825677399983652864 + (2272945023335744880473671875 : Int) * 1085004888848433535989537832960000) * (1085004888848433535989537832960000 : Int) = (1947361512210467486918015847595129 : Int) * 1085004888848433535989537832960000 * 1695320138825677399983652864 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G002082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G002082Y * q11EdgeS005G002082F01AtanValue.hi)) = N3.frac (1947361512210467486918015847595129) (1085004888848433535989537832960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1085004888848433535989537832960000 : Nat) := by decide +kernel
  have hInt79 : (1973398136871 : Int) * 1085004888848433535989537832960000 ≤ (1947361512202429827059870456678213 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (1947361512202429827059870456678213 : Int) * 1099511627776 < ((1973398136871 : Int)+1) * 1085004888848433535989537832960000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G002082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G002082Y * q11EdgeS005G002082F01AtanValue.lo))) = N3.frac (1973398136871) 1099511627776 := root129_rdn_cert (1973398136871 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1085004888848433535989537832960000 : Nat) := by decide +kernel
  have hInt83 : ((1973398136880 : Int)-1) * 1085004888848433535989537832960000 < (1947361512210467486918015847595129 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (1947361512210467486918015847595129 : Int) * 1099511627776 ≤ (1973398136880 : Int) * 1085004888848433535989537832960000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G002082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G002082Y * q11EdgeS005G002082F01AtanValue.hi))) = N3.frac (1973398136880) 1099511627776 := root129_rup_cert (1973398136880 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G002082F01.g.lo = N3.frac (1973398136871) (1099511627776) := by simp only [q11EdgeS005G002082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1973398136871 : Int) * 1099511627776 = (1973398136871 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G002082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G002082Y * q11EdgeS005G002082F01AtanValue.lo))) = q11EdgeS005G002082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G002082F01.g.hi = N3.frac (123337383555) (68719476736) := by simp only [q11EdgeS005G002082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (1973398136880 : Int) * 68719476736 = (123337383555 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G002082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G002082Y * q11EdgeS005G002082F01AtanValue.hi))) = q11EdgeS005G002082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G002082F01.l.lo = N3.frac (2535336722649) (2199023255552) := by simp only [q11EdgeS005G002082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (2535336722649 : Int) * 2199023255552 = (2535336722649 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082F01LogValue.lo) = q11EdgeS005G002082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G002082F01.l.hi = N3.frac (2535336722653) (2199023255552) := by simp only [q11EdgeS005G002082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (2535336722653 : Int) * 2199023255552 = (2535336722653 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082F01LogValue.hi) = q11EdgeS005G002082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G002082F01.a.lo = N3.frac (166980372793) (137438953472) := by simp only [q11EdgeS005G002082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (166980372793 : Int) * 137438953472 = (166980372793 : Int) * 137438953472 := by decide +kernel
  have hBridge110 : q11EdgeS005G002082F01AtanValue.lo = q11EdgeS005G002082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G002082F01.a.hi = N3.frac (667921491173) (549755813888) := by simp only [q11EdgeS005G002082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (667921491173 : Int) * 549755813888 = (667921491173 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G002082F01AtanValue.hi = q11EdgeS005G002082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G002082F01_exact : edge (q11EdgeS005G002082X + frequencyEdge 1) q11EdgeS005G002082Y = q11EdgeS005G002082F01 := by
  rw [q11EdgeS005G002082F01U_exact]
  exact q11EdgeS005G002082F01AtU_exact

end Li2Lean.P0.Q11Data
end
