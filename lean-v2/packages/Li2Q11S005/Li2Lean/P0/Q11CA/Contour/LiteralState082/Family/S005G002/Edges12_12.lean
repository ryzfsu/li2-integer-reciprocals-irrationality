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

def q11EdgeS005G002082F03U : Rat := ((2451739200704222939229 : Rat) / 493403098902687605000)
def q11EdgeS005G002082F03LogArgument : Rat := ((6307485714818401993471250351736331827114441 : Rat) / 243446618006775326481245492220636025000000)
def q11EdgeS005G002082F03AtanArgument : Rat := ((817246400234740979743 : Rat) / 181493987212500000000)
theorem q11EdgeS005G002082F03U_exact : q11EdgeS005G002082X + frequencyEdge 3 = q11EdgeS005G002082F03U := by
  have hBridge1 : q11EdgeS005G002082X = N3.frac (724828354544816321729) (493403098902687605000) := by simp only [q11EdgeS005G002082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (493403098902687605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (493403098902687605000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((724828354544816321729 : Int) * 2 + (7 : Int) * 493403098902687605000) * (493403098902687605000 : Int) = (2451739200704222939229 : Int) * 493403098902687605000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G002082X + frequencyEdge 3) = N3.frac (2451739200704222939229) (493403098902687605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G002082F03U = N3.frac (2451739200704222939229) (493403098902687605000) := by simp only [q11EdgeS005G002082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (493403098902687605000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (493403098902687605000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (2451739200704222939229 : Int) * 493403098902687605000 = (2451739200704222939229 : Int) * 493403098902687605000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G002082X + frequencyEdge 3) = q11EdgeS005G002082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G002082F03LogArgument_exact : q11EdgeS005G002082F03U ^ 2 + q11EdgeS005G002082Y ^ 2 = q11EdgeS005G002082F03LogArgument := by
  have hBridge1 : q11EdgeS005G002082F03U = N3.frac (2451739200704222939229) (493403098902687605000) := by simp only [q11EdgeS005G002082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (493403098902687605000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (493403098902687605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (243446618006775326481245492220636025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2451739200704222939229 : Int) * (2451739200704222939229 : Int) * (243446618006775326481245492220636025000000 : Int) = (6011025108269781971789844101736331827114441 : Int) * 493403098902687605000 * 493403098902687605000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G002082F03U * q11EdgeS005G002082F03U) = N3.frac (6011025108269781971789844101736331827114441) (243446618006775326481245492220636025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082F03U ^ 2) = (q11EdgeS005G002082F03U * q11EdgeS005G002082F03U) := pow_two q11EdgeS005G002082F03U
  have hBridge8 : (q11EdgeS005G002082F03U ^ 2) = N3.frac (6011025108269781971789844101736331827114441) (243446618006775326481245492220636025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((6011025108269781971789844101736331827114441 : Int) * 9737864720271013059249819688825441 + (11858424261944800867256250000000000 : Int) * 243446618006775326481245492220636025000000) * (243446618006775326481245492220636025000000 : Int) = (6307485714818401993471250351736331827114441 : Int) * 243446618006775326481245492220636025000000 * 9737864720271013059249819688825441 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G002082F03U ^ 2) + (q11EdgeS005G002082Y ^ 2)) = N3.frac (6307485714818401993471250351736331827114441) (243446618006775326481245492220636025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G002082F03LogArgument = N3.frac (6307485714818401993471250351736331827114441) (243446618006775326481245492220636025000000) := by simp only [q11EdgeS005G002082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (243446618006775326481245492220636025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (243446618006775326481245492220636025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (6307485714818401993471250351736331827114441 : Int) * 243446618006775326481245492220636025000000 = (6307485714818401993471250351736331827114441 : Int) * 243446618006775326481245492220636025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G002082F03U ^ 2) + (q11EdgeS005G002082Y ^ 2)) = q11EdgeS005G002082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G002082F03AtanArgument_exact : q11EdgeS005G002082F03U / q11EdgeS005G002082Y = q11EdgeS005G002082F03AtanArgument := by
  have hBridge1 : q11EdgeS005G002082F03U = N3.frac (2451739200704222939229) (493403098902687605000) := by simp only [q11EdgeS005G002082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G002082Y = N3.frac (108896392327500000) (98680619780537521) := by simp only [q11EdgeS005G002082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (493403098902687605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (98680619780537521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (181493987212500000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (108896392327500000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (2451739200704222939229 : Int) * 98680619780537521 * (181493987212500000000 : Int) = (817246400234740979743 : Int) * 493403098902687605000 * (108896392327500000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G002082F03U / q11EdgeS005G002082Y) = N3.frac (817246400234740979743) (181493987212500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G002082F03AtanArgument = N3.frac (817246400234740979743) (181493987212500000000) := by simp only [q11EdgeS005G002082F03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (181493987212500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (181493987212500000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (817246400234740979743 : Int) * 181493987212500000000 = (817246400234740979743 : Int) * 181493987212500000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G002082F03U / q11EdgeS005G002082Y) = q11EdgeS005G002082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G002082F03LogK : Int := 5
def q11EdgeS005G002082F03LogDown : Rat := ((890230312893 : Rat) / 1099511627776)
def q11EdgeS005G002082F03LogUp : Rat := ((445115156447 : Rat) / 549755813888)
def q11EdgeS005G002082F03LogY : Rat := ((-209281314883 : Rat) / 1989741940669)
theorem q11EdgeS005G002082F03LogK_exact : logRed q11EdgeS005G002082F03LogArgument = q11EdgeS005G002082F03LogK := by
  have hBridge1 : q11EdgeS005G002082F03LogArgument = N3.frac (6307485714818401993471250351736331827114441) (243446618006775326481245492220636025000000) := by simp only [q11EdgeS005G002082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (243446618006775326481245492220636025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (37527821241986627232326132766064141575161 : Int) * 6307485714818401993471250351736331827114441 + (-972312527198473946959659480421315576199966 : Int) * 243446618006775326481245492220636025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G002082F03LogArgument.num = (6307485714818401993471250351736331827114441 : Int) ∧ q11EdgeS005G002082F03LogArgument.den = (243446618006775326481245492220636025000000 : Nat) := N3.canonical hInt2 (37527821241986627232326132766064141575161) (-972312527198473946959659480421315576199966) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 6307485714818401993471250351736331827114441 := by decide +kernel
  have hInt6 : (6307485714818401993471250351736331827114441 : Nat) < 2 ^ (142 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 6307485714818401993471250351736331827114441 = 142 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 137 ≤ 243446618006775326481245492220636025000000 := by decide +kernel
  have hInt9 : (243446618006775326481245492220636025000000 : Nat) < 2 ^ (137 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 243446618006775326481245492220636025000000 = 137 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 5) = 32 := by decide +kernel
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (243446618006775326481245492220636025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (7790291776216810447399855751060352800000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (6307485714818401993471250351736331827114441 : Int) * 1 * (7790291776216810447399855751060352800000000 : Int) = (6307485714818401993471250351736331827114441 : Int) * 243446618006775326481245492220636025000000 * (32 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G002082F03LogArgument / pow2z (5 : Int)) = N3.frac (6307485714818401993471250351736331827114441) (7790291776216810447399855751060352800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (7790291776216810447399855751060352800000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (6307485714818401993471250351736331827114441 : Int) * 3 ≤ (4 : Int) * 7790291776216810447399855751060352800000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G002082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (7790291776216810447399855751060352800000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 7790291776216810447399855751060352800000000 ≤ (6307485714818401993471250351736331827114441 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G002082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (142 : Int) - 137 = 5 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G002082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G002082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 6307485714818401993471250351736331827114441 : Int) - (Nat.log2 243446618006775326481245492220636025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G002082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS005G002082F03LogDown_exact : rdn (q11EdgeS005G002082F03LogArgument / pow2z q11EdgeS005G002082F03LogK) = q11EdgeS005G002082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 5) = 32 := by decide +kernel
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G002082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS005G002082F03LogK]
  have hBridge8 : pow2z q11EdgeS005G002082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082F03LogArgument = N3.frac (6307485714818401993471250351736331827114441) (243446618006775326481245492220636025000000) := by simp only [q11EdgeS005G002082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (243446618006775326481245492220636025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (7790291776216810447399855751060352800000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (6307485714818401993471250351736331827114441 : Int) * 1 * (7790291776216810447399855751060352800000000 : Int) = (6307485714818401993471250351736331827114441 : Int) * 243446618006775326481245492220636025000000 * (32 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G002082F03LogArgument / pow2z q11EdgeS005G002082F03LogK) = N3.frac (6307485714818401993471250351736331827114441) (7790291776216810447399855751060352800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (7790291776216810447399855751060352800000000 : Nat) := by decide +kernel
  have hInt17 : (890230312893 : Int) * 7790291776216810447399855751060352800000000 ≤ (6307485714818401993471250351736331827114441 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (6307485714818401993471250351736331827114441 : Int) * 1099511627776 < ((890230312893 : Int)+1) * 7790291776216810447399855751060352800000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G002082F03LogArgument / pow2z q11EdgeS005G002082F03LogK)) = N3.frac (890230312893) 1099511627776 := root129_rdn_cert (890230312893 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G002082F03LogDown = N3.frac (890230312893) (1099511627776) := by simp only [q11EdgeS005G002082F03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (890230312893 : Int) * 1099511627776 = (890230312893 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G002082F03LogArgument / pow2z q11EdgeS005G002082F03LogK)) = q11EdgeS005G002082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G002082F03LogUp_exact : rup (q11EdgeS005G002082F03LogArgument / pow2z q11EdgeS005G002082F03LogK) = q11EdgeS005G002082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 5) = 32 := by decide +kernel
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G002082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS005G002082F03LogK]
  have hBridge8 : pow2z q11EdgeS005G002082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082F03LogArgument = N3.frac (6307485714818401993471250351736331827114441) (243446618006775326481245492220636025000000) := by simp only [q11EdgeS005G002082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (243446618006775326481245492220636025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (7790291776216810447399855751060352800000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (6307485714818401993471250351736331827114441 : Int) * 1 * (7790291776216810447399855751060352800000000 : Int) = (6307485714818401993471250351736331827114441 : Int) * 243446618006775326481245492220636025000000 * (32 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G002082F03LogArgument / pow2z q11EdgeS005G002082F03LogK) = N3.frac (6307485714818401993471250351736331827114441) (7790291776216810447399855751060352800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (7790291776216810447399855751060352800000000 : Nat) := by decide +kernel
  have hInt17 : ((890230312894 : Int)-1) * 7790291776216810447399855751060352800000000 < (6307485714818401993471250351736331827114441 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (6307485714818401993471250351736331827114441 : Int) * 1099511627776 ≤ (890230312894 : Int) * 7790291776216810447399855751060352800000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G002082F03LogArgument / pow2z q11EdgeS005G002082F03LogK)) = N3.frac (890230312894) 1099511627776 := root129_rup_cert (890230312894 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G002082F03LogUp = N3.frac (445115156447) (549755813888) := by simp only [q11EdgeS005G002082F03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (890230312894 : Int) * 549755813888 = (445115156447 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G002082F03LogArgument / pow2z q11EdgeS005G002082F03LogK)) = q11EdgeS005G002082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G002082F03LogY_exact : logCoordinate q11EdgeS005G002082F03LogDown = q11EdgeS005G002082F03LogY := by
  have hBridge1 : q11EdgeS005G002082F03LogDown = N3.frac (890230312893) (1099511627776) := by simp only [q11EdgeS005G002082F03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((890230312893 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-209281314883 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G002082F03LogDown - (1 : Rat)) = N3.frac (-209281314883) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((890230312893 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1989741940669 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G002082F03LogDown + (1 : Rat)) = N3.frac (1989741940669) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1989741940669 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1989741940669 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-209281314883 : Int) * 1099511627776 * (1989741940669 : Int) = (-209281314883 : Int) * 1099511627776 * (1989741940669 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G002082F03LogDown - (1 : Rat)) / (q11EdgeS005G002082F03LogDown + (1 : Rat))) = N3.frac (-209281314883) (1989741940669) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G002082F03LogDown = ((q11EdgeS005G002082F03LogDown - (1 : Rat)) / (q11EdgeS005G002082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G002082F03LogDown = N3.frac (-209281314883) (1989741940669) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G002082F03LogY = N3.frac (-209281314883) (1989741940669) := by simp only [q11EdgeS005G002082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1989741940669 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1989741940669 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-209281314883 : Int) * 1989741940669 = (-209281314883 : Int) * 1989741940669 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G002082F03LogDown = q11EdgeS005G002082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G002082F03LogH0 : Rat := ((483261263245590568684280970687873612106932120987638278651272564842914896790471747123374472196219088389846328657426012344043604 : Rat) / 481473891401833142900888705774636255482486514551754882281501481807939469581042049249702021770260513546183983905284021572231495)
def q11EdgeS005G002082F03LogH1 : Rat := ((40808816669427269650904924293989431594697383194987013056907236283676613946586329074085280343815879781 : Rat) / 121612784750964421592265136401089325822841319257021496490521001301566798850513652308969072396744841295)
def q11EdgeS005G002082F03LogH2 : Rat := ((6192465664436941402954793412525169646018691722204806797534356145844532573344 : Rat) / 30717489938703860121507430668716354061603393943478020944747519173475655843095)
def q11EdgeS005G002082F03LogH3 : Rat := ((223603493363853660584966090786141204014290558862505 : Rat) / 1551751635433033963692047692616326121021300240183379)
def q11EdgeS005G002082F03LogH4 : Rat := ((43943990913862038053576372 : Rat) / 391948226055266593300588539)
def q11EdgeS005G002082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G002082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G002082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G002082F03LogP1 : Rat := ((43798668759157397303689 : Rat) / 3959072990457238316167561)
def q11EdgeS005G002082F03LogP2 : Rat := ((1918323385074390184816693253415110567293008721 : Rat) / 15674258943768019835273209016326526474962628688721)
def q11EdgeS005G002082F03LogP3 : Rat := ((84020010515818759207121403221814547167031603861918978003305762471769 : Rat) / 62055535229704767922237233674174452649703826148440446353025291259546779481)
def q11EdgeS005G002082F03LogP4 : Rat := ((3679964609723267087302203112392937206650794830142781779624311504100042347706363724582055841 : Rat) / 245682393436291760792454821012301668328972362135396962607113133942559189596997277391856711912615841)
def q11EdgeS005G002082F03LogP5 : Rat := ((161177550986691302319277314482626467904184966686507290345038969626509608815202098903382668558956106316805833297449 : Rat) / 972674528084511399799775163181083344409063665761120974306063599611998928446549594443842468222748512214513098798553578933801)
def q11EdgeS005G002082F03LogP6 : Rat := ((7059362167078294879608857089796072329568172621852847017016585185655306898124546553314577601076208299142719453780708729683756288521989361 : Rat) / 3850889452645129583694820271350690295242185347876275633439549319908622417972864124309361772779034721605221625888896288934412828150238680958842629361)
theorem q11EdgeS005G002082F03LogH6_exact : hsum (q11EdgeS005G002082F03LogY ^ 2) 6 0 = q11EdgeS005G002082F03LogH6 := by
  have hBridge1 : q11EdgeS005G002082F03LogY = N3.frac (-209281314883) (1989741940669) := by simp only [q11EdgeS005G002082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1989741940669 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1989741940669 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3959072990457238316167561 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-209281314883 : Int) * (-209281314883 : Int) * (3959072990457238316167561 : Int) = (43798668759157397303689 : Int) * 1989741940669 * 1989741940669 := by decide +kernel
  have hBridge6 : (q11EdgeS005G002082F03LogY * q11EdgeS005G002082F03LogY) = N3.frac (43798668759157397303689) (3959072990457238316167561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082F03LogY ^ 2) = (q11EdgeS005G002082F03LogY * q11EdgeS005G002082F03LogY) := pow_two q11EdgeS005G002082F03LogY
  have hBridge8 : (q11EdgeS005G002082F03LogY ^ 2) = N3.frac (43798668759157397303689) (3959072990457238316167561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082F03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G002082F03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G002082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G002082F03LogH5_exact : hsum (q11EdgeS005G002082F03LogY ^ 2) 5 1 = q11EdgeS005G002082F03LogH5 := by
  have hBridge1 : q11EdgeS005G002082F03LogY = N3.frac (-209281314883) (1989741940669) := by simp only [q11EdgeS005G002082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1989741940669 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1989741940669 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3959072990457238316167561 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-209281314883 : Int) * (-209281314883 : Int) * (3959072990457238316167561 : Int) = (43798668759157397303689 : Int) * 1989741940669 * 1989741940669 := by decide +kernel
  have hBridge6 : (q11EdgeS005G002082F03LogY * q11EdgeS005G002082F03LogY) = N3.frac (43798668759157397303689) (3959072990457238316167561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082F03LogY ^ 2) = (q11EdgeS005G002082F03LogY * q11EdgeS005G002082F03LogY) := pow_two q11EdgeS005G002082F03LogY
  have hBridge8 : (q11EdgeS005G002082F03LogY ^ 2) = N3.frac (43798668759157397303689) (3959072990457238316167561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082F03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G002082F03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G002082F03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G002082F03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3959072990457238316167561 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (43798668759157397303689 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3959072990457238316167561 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G002082F03LogY ^ 2) * q11EdgeS005G002082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G002082F03LogY ^ 2) * q11EdgeS005G002082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G002082F03LogY ^ 2) * q11EdgeS005G002082F03LogH6)) = q11EdgeS005G002082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G002082F03LogY ^ 2) 5 0 q11EdgeS005G002082F03LogH6 q11EdgeS005G002082F03LogH5 q11EdgeS005G002082F03LogH6_exact hBridge32
theorem q11EdgeS005G002082F03LogH4_exact : hsum (q11EdgeS005G002082F03LogY ^ 2) 4 2 = q11EdgeS005G002082F03LogH4 := by
  have hBridge1 : q11EdgeS005G002082F03LogY = N3.frac (-209281314883) (1989741940669) := by simp only [q11EdgeS005G002082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1989741940669 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1989741940669 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3959072990457238316167561 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-209281314883 : Int) * (-209281314883 : Int) * (3959072990457238316167561 : Int) = (43798668759157397303689 : Int) * 1989741940669 * 1989741940669 := by decide +kernel
  have hBridge6 : (q11EdgeS005G002082F03LogY * q11EdgeS005G002082F03LogY) = N3.frac (43798668759157397303689) (3959072990457238316167561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082F03LogY ^ 2) = (q11EdgeS005G002082F03LogY * q11EdgeS005G002082F03LogY) := pow_two q11EdgeS005G002082F03LogY
  have hBridge8 : (q11EdgeS005G002082F03LogY ^ 2) = N3.frac (43798668759157397303689) (3959072990457238316167561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082F03LogH4 = N3.frac (43943990913862038053576372) (391948226055266593300588539) := by simp only [q11EdgeS005G002082F03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G002082F03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G002082F03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3959072990457238316167561 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (43549802895029621477843171 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (43798668759157397303689 : Int) * (1 : Int) * (43549802895029621477843171 : Int) = (43798668759157397303689 : Int) * 3959072990457238316167561 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G002082F03LogY ^ 2) * q11EdgeS005G002082F03LogH5) = N3.frac (43798668759157397303689) (43549802895029621477843171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (43549802895029621477843171 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (391948226055266593300588539 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 43549802895029621477843171 + (43798668759157397303689 : Int) * 9) * (391948226055266593300588539 : Int) = (43943990913862038053576372 : Int) * 9 * 43549802895029621477843171 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G002082F03LogY ^ 2) * q11EdgeS005G002082F03LogH5)) = N3.frac (43943990913862038053576372) (391948226055266593300588539) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (391948226055266593300588539 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (391948226055266593300588539 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (43943990913862038053576372 : Int) * 391948226055266593300588539 = (43943990913862038053576372 : Int) * 391948226055266593300588539 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G002082F03LogY ^ 2) * q11EdgeS005G002082F03LogH5)) = q11EdgeS005G002082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G002082F03LogY ^ 2) 4 1 q11EdgeS005G002082F03LogH5 q11EdgeS005G002082F03LogH4 q11EdgeS005G002082F03LogH5_exact hBridge32
theorem q11EdgeS005G002082F03LogH3_exact : hsum (q11EdgeS005G002082F03LogY ^ 2) 3 3 = q11EdgeS005G002082F03LogH3 := by
  have hBridge1 : q11EdgeS005G002082F03LogY = N3.frac (-209281314883) (1989741940669) := by simp only [q11EdgeS005G002082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1989741940669 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1989741940669 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3959072990457238316167561 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-209281314883 : Int) * (-209281314883 : Int) * (3959072990457238316167561 : Int) = (43798668759157397303689 : Int) * 1989741940669 * 1989741940669 := by decide +kernel
  have hBridge6 : (q11EdgeS005G002082F03LogY * q11EdgeS005G002082F03LogY) = N3.frac (43798668759157397303689) (3959072990457238316167561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082F03LogY ^ 2) = (q11EdgeS005G002082F03LogY * q11EdgeS005G002082F03LogY) := pow_two q11EdgeS005G002082F03LogY
  have hBridge8 : (q11EdgeS005G002082F03LogY ^ 2) = N3.frac (43798668759157397303689) (3959072990457238316167561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082F03LogH3 = N3.frac (223603493363853660584966090786141204014290558862505) (1551751635433033963692047692616326121021300240183379) := by simp only [q11EdgeS005G002082F03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G002082F03LogH4 = N3.frac (43943990913862038053576372) (391948226055266593300588539) := by simp only [q11EdgeS005G002082F03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3959072990457238316167561 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (391948226055266593300588539 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1551751635433033963692047692616326121021300240183379 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (43798668759157397303689 : Int) * (43943990913862038053576372 : Int) * (1551751635433033963692047692616326121021300240183379 : Int) = (1924688301991665771816420412380329582676238836308 : Int) * 3959072990457238316167561 * 391948226055266593300588539 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G002082F03LogY ^ 2) * q11EdgeS005G002082F03LogH4) = N3.frac (1924688301991665771816420412380329582676238836308) (1551751635433033963692047692616326121021300240183379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1551751635433033963692047692616326121021300240183379 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1551751635433033963692047692616326121021300240183379 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1551751635433033963692047692616326121021300240183379 + (1924688301991665771816420412380329582676238836308 : Int) * 7) * (1551751635433033963692047692616326121021300240183379 : Int) = (223603493363853660584966090786141204014290558862505 : Int) * 7 * 1551751635433033963692047692616326121021300240183379 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G002082F03LogY ^ 2) * q11EdgeS005G002082F03LogH4)) = N3.frac (223603493363853660584966090786141204014290558862505) (1551751635433033963692047692616326121021300240183379) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1551751635433033963692047692616326121021300240183379 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1551751635433033963692047692616326121021300240183379 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (223603493363853660584966090786141204014290558862505 : Int) * 1551751635433033963692047692616326121021300240183379 = (223603493363853660584966090786141204014290558862505 : Int) * 1551751635433033963692047692616326121021300240183379 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G002082F03LogY ^ 2) * q11EdgeS005G002082F03LogH4)) = q11EdgeS005G002082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G002082F03LogY ^ 2) 3 2 q11EdgeS005G002082F03LogH4 q11EdgeS005G002082F03LogH3 q11EdgeS005G002082F03LogH4_exact hBridge32
theorem q11EdgeS005G002082F03LogH2_exact : hsum (q11EdgeS005G002082F03LogY ^ 2) 2 4 = q11EdgeS005G002082F03LogH2 := by
  have hBridge1 : q11EdgeS005G002082F03LogY = N3.frac (-209281314883) (1989741940669) := by simp only [q11EdgeS005G002082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1989741940669 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1989741940669 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3959072990457238316167561 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-209281314883 : Int) * (-209281314883 : Int) * (3959072990457238316167561 : Int) = (43798668759157397303689 : Int) * 1989741940669 * 1989741940669 := by decide +kernel
  have hBridge6 : (q11EdgeS005G002082F03LogY * q11EdgeS005G002082F03LogY) = N3.frac (43798668759157397303689) (3959072990457238316167561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082F03LogY ^ 2) = (q11EdgeS005G002082F03LogY * q11EdgeS005G002082F03LogY) := pow_two q11EdgeS005G002082F03LogY
  have hBridge8 : (q11EdgeS005G002082F03LogY ^ 2) = N3.frac (43798668759157397303689) (3959072990457238316167561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082F03LogH2 = N3.frac (6192465664436941402954793412525169646018691722204806797534356145844532573344) (30717489938703860121507430668716354061603393943478020944747519173475655843095) := by simp only [q11EdgeS005G002082F03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G002082F03LogH3 = N3.frac (223603493363853660584966090786141204014290558862505) (1551751635433033963692047692616326121021300240183379) := by simp only [q11EdgeS005G002082F03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3959072990457238316167561 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1551751635433033963692047692616326121021300240183379 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (6143497987740772024301486133743270812320678788695604188949503834695131168619 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (43798668759157397303689 : Int) * (223603493363853660584966090786141204014290558862505 : Int) * (6143497987740772024301486133743270812320678788695604188949503834695131168619 : Int) = (9793535339233875730661455756379766739602586701840521716970462229880280945 : Int) * 3959072990457238316167561 * 1551751635433033963692047692616326121021300240183379 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G002082F03LogY ^ 2) * q11EdgeS005G002082F03LogH3) = N3.frac (9793535339233875730661455756379766739602586701840521716970462229880280945) (6143497987740772024301486133743270812320678788695604188949503834695131168619) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (6143497987740772024301486133743270812320678788695604188949503834695131168619 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (30717489938703860121507430668716354061603393943478020944747519173475655843095 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 6143497987740772024301486133743270812320678788695604188949503834695131168619 + (9793535339233875730661455756379766739602586701840521716970462229880280945 : Int) * 5) * (30717489938703860121507430668716354061603393943478020944747519173475655843095 : Int) = (6192465664436941402954793412525169646018691722204806797534356145844532573344 : Int) * 5 * 6143497987740772024301486133743270812320678788695604188949503834695131168619 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G002082F03LogY ^ 2) * q11EdgeS005G002082F03LogH3)) = N3.frac (6192465664436941402954793412525169646018691722204806797534356145844532573344) (30717489938703860121507430668716354061603393943478020944747519173475655843095) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (30717489938703860121507430668716354061603393943478020944747519173475655843095 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (30717489938703860121507430668716354061603393943478020944747519173475655843095 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (6192465664436941402954793412525169646018691722204806797534356145844532573344 : Int) * 30717489938703860121507430668716354061603393943478020944747519173475655843095 = (6192465664436941402954793412525169646018691722204806797534356145844532573344 : Int) * 30717489938703860121507430668716354061603393943478020944747519173475655843095 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G002082F03LogY ^ 2) * q11EdgeS005G002082F03LogH3)) = q11EdgeS005G002082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G002082F03LogY ^ 2) 2 3 q11EdgeS005G002082F03LogH3 q11EdgeS005G002082F03LogH2 q11EdgeS005G002082F03LogH3_exact hBridge32
theorem q11EdgeS005G002082F03LogH1_exact : hsum (q11EdgeS005G002082F03LogY ^ 2) 1 5 = q11EdgeS005G002082F03LogH1 := by
  have hBridge1 : q11EdgeS005G002082F03LogY = N3.frac (-209281314883) (1989741940669) := by simp only [q11EdgeS005G002082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1989741940669 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1989741940669 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3959072990457238316167561 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-209281314883 : Int) * (-209281314883 : Int) * (3959072990457238316167561 : Int) = (43798668759157397303689 : Int) * 1989741940669 * 1989741940669 := by decide +kernel
  have hBridge6 : (q11EdgeS005G002082F03LogY * q11EdgeS005G002082F03LogY) = N3.frac (43798668759157397303689) (3959072990457238316167561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082F03LogY ^ 2) = (q11EdgeS005G002082F03LogY * q11EdgeS005G002082F03LogY) := pow_two q11EdgeS005G002082F03LogY
  have hBridge8 : (q11EdgeS005G002082F03LogY ^ 2) = N3.frac (43798668759157397303689) (3959072990457238316167561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082F03LogH1 = N3.frac (40808816669427269650904924293989431594697383194987013056907236283676613946586329074085280343815879781) (121612784750964421592265136401089325822841319257021496490521001301566798850513652308969072396744841295) := by simp only [q11EdgeS005G002082F03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G002082F03LogH2 = N3.frac (6192465664436941402954793412525169646018691722204806797534356145844532573344) (30717489938703860121507430668716354061603393943478020944747519173475655843095) := by simp only [q11EdgeS005G002082F03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3959072990457238316167561 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (30717489938703860121507430668716354061603393943478020944747519173475655843095 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (121612784750964421592265136401089325822841319257021496490521001301566798850513652308969072396744841295 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (43798668759157397303689 : Int) * (6192465664436941402954793412525169646018691722204806797534356145844532573344 : Int) * (121612784750964421592265136401089325822841319257021496490521001301566798850513652308969072396744841295 : Int) = (271221752439129120149878826959656320416943442646514226733569183154347663081778304428922878234266016 : Int) * 3959072990457238316167561 * 30717489938703860121507430668716354061603393943478020944747519173475655843095 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G002082F03LogY ^ 2) * q11EdgeS005G002082F03LogH2) = N3.frac (271221752439129120149878826959656320416943442646514226733569183154347663081778304428922878234266016) (121612784750964421592265136401089325822841319257021496490521001301566798850513652308969072396744841295) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (121612784750964421592265136401089325822841319257021496490521001301566798850513652308969072396744841295 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (121612784750964421592265136401089325822841319257021496490521001301566798850513652308969072396744841295 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 121612784750964421592265136401089325822841319257021496490521001301566798850513652308969072396744841295 + (271221752439129120149878826959656320416943442646514226733569183154347663081778304428922878234266016 : Int) * 3) * (121612784750964421592265136401089325822841319257021496490521001301566798850513652308969072396744841295 : Int) = (40808816669427269650904924293989431594697383194987013056907236283676613946586329074085280343815879781 : Int) * 3 * 121612784750964421592265136401089325822841319257021496490521001301566798850513652308969072396744841295 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G002082F03LogY ^ 2) * q11EdgeS005G002082F03LogH2)) = N3.frac (40808816669427269650904924293989431594697383194987013056907236283676613946586329074085280343815879781) (121612784750964421592265136401089325822841319257021496490521001301566798850513652308969072396744841295) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (121612784750964421592265136401089325822841319257021496490521001301566798850513652308969072396744841295 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (121612784750964421592265136401089325822841319257021496490521001301566798850513652308969072396744841295 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (40808816669427269650904924293989431594697383194987013056907236283676613946586329074085280343815879781 : Int) * 121612784750964421592265136401089325822841319257021496490521001301566798850513652308969072396744841295 = (40808816669427269650904924293989431594697383194987013056907236283676613946586329074085280343815879781 : Int) * 121612784750964421592265136401089325822841319257021496490521001301566798850513652308969072396744841295 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G002082F03LogY ^ 2) * q11EdgeS005G002082F03LogH2)) = q11EdgeS005G002082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G002082F03LogY ^ 2) 1 4 q11EdgeS005G002082F03LogH2 q11EdgeS005G002082F03LogH1 q11EdgeS005G002082F03LogH2_exact hBridge32
theorem q11EdgeS005G002082F03LogH0_exact : hsum (q11EdgeS005G002082F03LogY ^ 2) 0 6 = q11EdgeS005G002082F03LogH0 := by
  have hBridge1 : q11EdgeS005G002082F03LogY = N3.frac (-209281314883) (1989741940669) := by simp only [q11EdgeS005G002082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1989741940669 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1989741940669 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3959072990457238316167561 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-209281314883 : Int) * (-209281314883 : Int) * (3959072990457238316167561 : Int) = (43798668759157397303689 : Int) * 1989741940669 * 1989741940669 := by decide +kernel
  have hBridge6 : (q11EdgeS005G002082F03LogY * q11EdgeS005G002082F03LogY) = N3.frac (43798668759157397303689) (3959072990457238316167561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082F03LogY ^ 2) = (q11EdgeS005G002082F03LogY * q11EdgeS005G002082F03LogY) := pow_two q11EdgeS005G002082F03LogY
  have hBridge8 : (q11EdgeS005G002082F03LogY ^ 2) = N3.frac (43798668759157397303689) (3959072990457238316167561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082F03LogH0 = N3.frac (483261263245590568684280970687873612106932120987638278651272564842914896790471747123374472196219088389846328657426012344043604) (481473891401833142900888705774636255482486514551754882281501481807939469581042049249702021770260513546183983905284021572231495) := by simp only [q11EdgeS005G002082F03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G002082F03LogH1 = N3.frac (40808816669427269650904924293989431594697383194987013056907236283676613946586329074085280343815879781) (121612784750964421592265136401089325822841319257021496490521001301566798850513652308969072396744841295) := by simp only [q11EdgeS005G002082F03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3959072990457238316167561 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (121612784750964421592265136401089325822841319257021496490521001301566798850513652308969072396744841295 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (481473891401833142900888705774636255482486514551754882281501481807939469581042049249702021770260513546183983905284021572231495 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (43798668759157397303689 : Int) * (40808816669427269650904924293989431594697383194987013056907236283676613946586329074085280343815879781 : Int) * (481473891401833142900888705774636255482486514551754882281501481807939469581042049249702021770260513546183983905284021572231495 : Int) = (1787371843757425783392264913237356624445606435883396369771083034975427209429697873672450425958574843662344752141990771812109 : Int) * 3959072990457238316167561 * 121612784750964421592265136401089325822841319257021496490521001301566798850513652308969072396744841295 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G002082F03LogY ^ 2) * q11EdgeS005G002082F03LogH1) = N3.frac (1787371843757425783392264913237356624445606435883396369771083034975427209429697873672450425958574843662344752141990771812109) (481473891401833142900888705774636255482486514551754882281501481807939469581042049249702021770260513546183983905284021572231495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (481473891401833142900888705774636255482486514551754882281501481807939469581042049249702021770260513546183983905284021572231495 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (481473891401833142900888705774636255482486514551754882281501481807939469581042049249702021770260513546183983905284021572231495 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 481473891401833142900888705774636255482486514551754882281501481807939469581042049249702021770260513546183983905284021572231495 + (1787371843757425783392264913237356624445606435883396369771083034975427209429697873672450425958574843662344752141990771812109 : Int) * 1) * (481473891401833142900888705774636255482486514551754882281501481807939469581042049249702021770260513546183983905284021572231495 : Int) = (483261263245590568684280970687873612106932120987638278651272564842914896790471747123374472196219088389846328657426012344043604 : Int) * 1 * 481473891401833142900888705774636255482486514551754882281501481807939469581042049249702021770260513546183983905284021572231495 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G002082F03LogY ^ 2) * q11EdgeS005G002082F03LogH1)) = N3.frac (483261263245590568684280970687873612106932120987638278651272564842914896790471747123374472196219088389846328657426012344043604) (481473891401833142900888705774636255482486514551754882281501481807939469581042049249702021770260513546183983905284021572231495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (481473891401833142900888705774636255482486514551754882281501481807939469581042049249702021770260513546183983905284021572231495 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (481473891401833142900888705774636255482486514551754882281501481807939469581042049249702021770260513546183983905284021572231495 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (483261263245590568684280970687873612106932120987638278651272564842914896790471747123374472196219088389846328657426012344043604 : Int) * 481473891401833142900888705774636255482486514551754882281501481807939469581042049249702021770260513546183983905284021572231495 = (483261263245590568684280970687873612106932120987638278651272564842914896790471747123374472196219088389846328657426012344043604 : Int) * 481473891401833142900888705774636255482486514551754882281501481807939469581042049249702021770260513546183983905284021572231495 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G002082F03LogY ^ 2) * q11EdgeS005G002082F03LogH1)) = q11EdgeS005G002082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G002082F03LogY ^ 2) 0 5 q11EdgeS005G002082F03LogH1 q11EdgeS005G002082F03LogH0 q11EdgeS005G002082F03LogH1_exact hBridge32
theorem q11EdgeS005G002082F03LogP0_exact : (q11EdgeS005G002082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G002082F03LogP0 := by
  have hBridge1 : q11EdgeS005G002082F03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G002082F03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G002082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G002082F03LogP1_exact : (q11EdgeS005G002082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G002082F03LogP1 := by
  have hBridge1 : q11EdgeS005G002082F03LogP1 = N3.frac (43798668759157397303689) (3959072990457238316167561) := by simp only [q11EdgeS005G002082F03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G002082F03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G002082F03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G002082F03LogY = N3.frac (-209281314883) (1989741940669) := by simp only [q11EdgeS005G002082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1989741940669 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1989741940669 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3959072990457238316167561 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-209281314883 : Int) * (-209281314883 : Int) * (3959072990457238316167561 : Int) = (43798668759157397303689 : Int) * 1989741940669 * 1989741940669 := by decide +kernel
  have hBridge8 : (q11EdgeS005G002082F03LogY * q11EdgeS005G002082F03LogY) = N3.frac (43798668759157397303689) (3959072990457238316167561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082F03LogY ^ 2) = (q11EdgeS005G002082F03LogY * q11EdgeS005G002082F03LogY) := pow_two q11EdgeS005G002082F03LogY
  have hBridge10 : (q11EdgeS005G002082F03LogY ^ 2) = N3.frac (43798668759157397303689) (3959072990457238316167561) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3959072990457238316167561 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3959072990457238316167561 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (43798668759157397303689 : Int) * (3959072990457238316167561 : Int) = (43798668759157397303689 : Int) * 1 * 3959072990457238316167561 := by decide +kernel
  have hBridge15 : (q11EdgeS005G002082F03LogP0 * (q11EdgeS005G002082F03LogY ^ 2)) = N3.frac (43798668759157397303689) (3959072990457238316167561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3959072990457238316167561 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3959072990457238316167561 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (43798668759157397303689 : Int) * 3959072990457238316167561 = (43798668759157397303689 : Int) * 3959072990457238316167561 := by decide +kernel
  have hBridge19 : (q11EdgeS005G002082F03LogP0 * (q11EdgeS005G002082F03LogY ^ 2)) = q11EdgeS005G002082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082F03LogY ^ 2) 0 q11EdgeS005G002082F03LogP0 q11EdgeS005G002082F03LogP1 q11EdgeS005G002082F03LogP0_exact hBridge19
theorem q11EdgeS005G002082F03LogP2_exact : (q11EdgeS005G002082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G002082F03LogP2 := by
  have hBridge1 : q11EdgeS005G002082F03LogP2 = N3.frac (1918323385074390184816693253415110567293008721) (15674258943768019835273209016326526474962628688721) := by simp only [q11EdgeS005G002082F03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G002082F03LogP1 = N3.frac (43798668759157397303689) (3959072990457238316167561) := by simp only [q11EdgeS005G002082F03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G002082F03LogY = N3.frac (-209281314883) (1989741940669) := by simp only [q11EdgeS005G002082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1989741940669 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1989741940669 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3959072990457238316167561 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-209281314883 : Int) * (-209281314883 : Int) * (3959072990457238316167561 : Int) = (43798668759157397303689 : Int) * 1989741940669 * 1989741940669 := by decide +kernel
  have hBridge8 : (q11EdgeS005G002082F03LogY * q11EdgeS005G002082F03LogY) = N3.frac (43798668759157397303689) (3959072990457238316167561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082F03LogY ^ 2) = (q11EdgeS005G002082F03LogY * q11EdgeS005G002082F03LogY) := pow_two q11EdgeS005G002082F03LogY
  have hBridge10 : (q11EdgeS005G002082F03LogY ^ 2) = N3.frac (43798668759157397303689) (3959072990457238316167561) := hBridge9.trans hBridge8
  have hInt11 : (3959072990457238316167561 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3959072990457238316167561 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (15674258943768019835273209016326526474962628688721 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (43798668759157397303689 : Int) * (43798668759157397303689 : Int) * (15674258943768019835273209016326526474962628688721 : Int) = (1918323385074390184816693253415110567293008721 : Int) * 3959072990457238316167561 * 3959072990457238316167561 := by decide +kernel
  have hBridge15 : (q11EdgeS005G002082F03LogP1 * (q11EdgeS005G002082F03LogY ^ 2)) = N3.frac (1918323385074390184816693253415110567293008721) (15674258943768019835273209016326526474962628688721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15674258943768019835273209016326526474962628688721 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (15674258943768019835273209016326526474962628688721 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1918323385074390184816693253415110567293008721 : Int) * 15674258943768019835273209016326526474962628688721 = (1918323385074390184816693253415110567293008721 : Int) * 15674258943768019835273209016326526474962628688721 := by decide +kernel
  have hBridge19 : (q11EdgeS005G002082F03LogP1 * (q11EdgeS005G002082F03LogY ^ 2)) = q11EdgeS005G002082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082F03LogY ^ 2) 1 q11EdgeS005G002082F03LogP1 q11EdgeS005G002082F03LogP2 q11EdgeS005G002082F03LogP1_exact hBridge19
theorem q11EdgeS005G002082F03LogP3_exact : (q11EdgeS005G002082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G002082F03LogP3 := by
  have hBridge1 : q11EdgeS005G002082F03LogP3 = N3.frac (84020010515818759207121403221814547167031603861918978003305762471769) (62055535229704767922237233674174452649703826148440446353025291259546779481) := by simp only [q11EdgeS005G002082F03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G002082F03LogP2 = N3.frac (1918323385074390184816693253415110567293008721) (15674258943768019835273209016326526474962628688721) := by simp only [q11EdgeS005G002082F03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G002082F03LogY = N3.frac (-209281314883) (1989741940669) := by simp only [q11EdgeS005G002082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1989741940669 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1989741940669 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3959072990457238316167561 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-209281314883 : Int) * (-209281314883 : Int) * (3959072990457238316167561 : Int) = (43798668759157397303689 : Int) * 1989741940669 * 1989741940669 := by decide +kernel
  have hBridge8 : (q11EdgeS005G002082F03LogY * q11EdgeS005G002082F03LogY) = N3.frac (43798668759157397303689) (3959072990457238316167561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082F03LogY ^ 2) = (q11EdgeS005G002082F03LogY * q11EdgeS005G002082F03LogY) := pow_two q11EdgeS005G002082F03LogY
  have hBridge10 : (q11EdgeS005G002082F03LogY ^ 2) = N3.frac (43798668759157397303689) (3959072990457238316167561) := hBridge9.trans hBridge8
  have hInt11 : (15674258943768019835273209016326526474962628688721 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3959072990457238316167561 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (62055535229704767922237233674174452649703826148440446353025291259546779481 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1918323385074390184816693253415110567293008721 : Int) * (43798668759157397303689 : Int) * (62055535229704767922237233674174452649703826148440446353025291259546779481 : Int) = (84020010515818759207121403221814547167031603861918978003305762471769 : Int) * 15674258943768019835273209016326526474962628688721 * 3959072990457238316167561 := by decide +kernel
  have hBridge15 : (q11EdgeS005G002082F03LogP2 * (q11EdgeS005G002082F03LogY ^ 2)) = N3.frac (84020010515818759207121403221814547167031603861918978003305762471769) (62055535229704767922237233674174452649703826148440446353025291259546779481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (62055535229704767922237233674174452649703826148440446353025291259546779481 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (62055535229704767922237233674174452649703826148440446353025291259546779481 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (84020010515818759207121403221814547167031603861918978003305762471769 : Int) * 62055535229704767922237233674174452649703826148440446353025291259546779481 = (84020010515818759207121403221814547167031603861918978003305762471769 : Int) * 62055535229704767922237233674174452649703826148440446353025291259546779481 := by decide +kernel
  have hBridge19 : (q11EdgeS005G002082F03LogP2 * (q11EdgeS005G002082F03LogY ^ 2)) = q11EdgeS005G002082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082F03LogY ^ 2) 2 q11EdgeS005G002082F03LogP2 q11EdgeS005G002082F03LogP3 q11EdgeS005G002082F03LogP2_exact hBridge19
theorem q11EdgeS005G002082F03LogP4_exact : (q11EdgeS005G002082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G002082F03LogP4 := by
  have hBridge1 : q11EdgeS005G002082F03LogP4 = N3.frac (3679964609723267087302203112392937206650794830142781779624311504100042347706363724582055841) (245682393436291760792454821012301668328972362135396962607113133942559189596997277391856711912615841) := by simp only [q11EdgeS005G002082F03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G002082F03LogP3 = N3.frac (84020010515818759207121403221814547167031603861918978003305762471769) (62055535229704767922237233674174452649703826148440446353025291259546779481) := by simp only [q11EdgeS005G002082F03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G002082F03LogY = N3.frac (-209281314883) (1989741940669) := by simp only [q11EdgeS005G002082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1989741940669 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1989741940669 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3959072990457238316167561 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-209281314883 : Int) * (-209281314883 : Int) * (3959072990457238316167561 : Int) = (43798668759157397303689 : Int) * 1989741940669 * 1989741940669 := by decide +kernel
  have hBridge8 : (q11EdgeS005G002082F03LogY * q11EdgeS005G002082F03LogY) = N3.frac (43798668759157397303689) (3959072990457238316167561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082F03LogY ^ 2) = (q11EdgeS005G002082F03LogY * q11EdgeS005G002082F03LogY) := pow_two q11EdgeS005G002082F03LogY
  have hBridge10 : (q11EdgeS005G002082F03LogY ^ 2) = N3.frac (43798668759157397303689) (3959072990457238316167561) := hBridge9.trans hBridge8
  have hInt11 : (62055535229704767922237233674174452649703826148440446353025291259546779481 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3959072990457238316167561 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (245682393436291760792454821012301668328972362135396962607113133942559189596997277391856711912615841 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (84020010515818759207121403221814547167031603861918978003305762471769 : Int) * (43798668759157397303689 : Int) * (245682393436291760792454821012301668328972362135396962607113133942559189596997277391856711912615841 : Int) = (3679964609723267087302203112392937206650794830142781779624311504100042347706363724582055841 : Int) * 62055535229704767922237233674174452649703826148440446353025291259546779481 * 3959072990457238316167561 := by decide +kernel
  have hBridge15 : (q11EdgeS005G002082F03LogP3 * (q11EdgeS005G002082F03LogY ^ 2)) = N3.frac (3679964609723267087302203112392937206650794830142781779624311504100042347706363724582055841) (245682393436291760792454821012301668328972362135396962607113133942559189596997277391856711912615841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (245682393436291760792454821012301668328972362135396962607113133942559189596997277391856711912615841 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (245682393436291760792454821012301668328972362135396962607113133942559189596997277391856711912615841 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3679964609723267087302203112392937206650794830142781779624311504100042347706363724582055841 : Int) * 245682393436291760792454821012301668328972362135396962607113133942559189596997277391856711912615841 = (3679964609723267087302203112392937206650794830142781779624311504100042347706363724582055841 : Int) * 245682393436291760792454821012301668328972362135396962607113133942559189596997277391856711912615841 := by decide +kernel
  have hBridge19 : (q11EdgeS005G002082F03LogP3 * (q11EdgeS005G002082F03LogY ^ 2)) = q11EdgeS005G002082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082F03LogY ^ 2) 3 q11EdgeS005G002082F03LogP3 q11EdgeS005G002082F03LogP4 q11EdgeS005G002082F03LogP3_exact hBridge19
theorem q11EdgeS005G002082F03LogP5_exact : (q11EdgeS005G002082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G002082F03LogP5 := by
  have hBridge1 : q11EdgeS005G002082F03LogP5 = N3.frac (161177550986691302319277314482626467904184966686507290345038969626509608815202098903382668558956106316805833297449) (972674528084511399799775163181083344409063665761120974306063599611998928446549594443842468222748512214513098798553578933801) := by simp only [q11EdgeS005G002082F03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G002082F03LogP4 = N3.frac (3679964609723267087302203112392937206650794830142781779624311504100042347706363724582055841) (245682393436291760792454821012301668328972362135396962607113133942559189596997277391856711912615841) := by simp only [q11EdgeS005G002082F03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G002082F03LogY = N3.frac (-209281314883) (1989741940669) := by simp only [q11EdgeS005G002082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1989741940669 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1989741940669 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3959072990457238316167561 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-209281314883 : Int) * (-209281314883 : Int) * (3959072990457238316167561 : Int) = (43798668759157397303689 : Int) * 1989741940669 * 1989741940669 := by decide +kernel
  have hBridge8 : (q11EdgeS005G002082F03LogY * q11EdgeS005G002082F03LogY) = N3.frac (43798668759157397303689) (3959072990457238316167561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082F03LogY ^ 2) = (q11EdgeS005G002082F03LogY * q11EdgeS005G002082F03LogY) := pow_two q11EdgeS005G002082F03LogY
  have hBridge10 : (q11EdgeS005G002082F03LogY ^ 2) = N3.frac (43798668759157397303689) (3959072990457238316167561) := hBridge9.trans hBridge8
  have hInt11 : (245682393436291760792454821012301668328972362135396962607113133942559189596997277391856711912615841 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3959072990457238316167561 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (972674528084511399799775163181083344409063665761120974306063599611998928446549594443842468222748512214513098798553578933801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3679964609723267087302203112392937206650794830142781779624311504100042347706363724582055841 : Int) * (43798668759157397303689 : Int) * (972674528084511399799775163181083344409063665761120974306063599611998928446549594443842468222748512214513098798553578933801 : Int) = (161177550986691302319277314482626467904184966686507290345038969626509608815202098903382668558956106316805833297449 : Int) * 245682393436291760792454821012301668328972362135396962607113133942559189596997277391856711912615841 * 3959072990457238316167561 := by decide +kernel
  have hBridge15 : (q11EdgeS005G002082F03LogP4 * (q11EdgeS005G002082F03LogY ^ 2)) = N3.frac (161177550986691302319277314482626467904184966686507290345038969626509608815202098903382668558956106316805833297449) (972674528084511399799775163181083344409063665761120974306063599611998928446549594443842468222748512214513098798553578933801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (972674528084511399799775163181083344409063665761120974306063599611998928446549594443842468222748512214513098798553578933801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (972674528084511399799775163181083344409063665761120974306063599611998928446549594443842468222748512214513098798553578933801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (161177550986691302319277314482626467904184966686507290345038969626509608815202098903382668558956106316805833297449 : Int) * 972674528084511399799775163181083344409063665761120974306063599611998928446549594443842468222748512214513098798553578933801 = (161177550986691302319277314482626467904184966686507290345038969626509608815202098903382668558956106316805833297449 : Int) * 972674528084511399799775163181083344409063665761120974306063599611998928446549594443842468222748512214513098798553578933801 := by decide +kernel
  have hBridge19 : (q11EdgeS005G002082F03LogP4 * (q11EdgeS005G002082F03LogY ^ 2)) = q11EdgeS005G002082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082F03LogY ^ 2) 4 q11EdgeS005G002082F03LogP4 q11EdgeS005G002082F03LogP5 q11EdgeS005G002082F03LogP4_exact hBridge19
theorem q11EdgeS005G002082F03LogP6_exact : (q11EdgeS005G002082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G002082F03LogP6 := by
  have hBridge1 : q11EdgeS005G002082F03LogP6 = N3.frac (7059362167078294879608857089796072329568172621852847017016585185655306898124546553314577601076208299142719453780708729683756288521989361) (3850889452645129583694820271350690295242185347876275633439549319908622417972864124309361772779034721605221625888896288934412828150238680958842629361) := by simp only [q11EdgeS005G002082F03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G002082F03LogP5 = N3.frac (161177550986691302319277314482626467904184966686507290345038969626509608815202098903382668558956106316805833297449) (972674528084511399799775163181083344409063665761120974306063599611998928446549594443842468222748512214513098798553578933801) := by simp only [q11EdgeS005G002082F03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G002082F03LogY = N3.frac (-209281314883) (1989741940669) := by simp only [q11EdgeS005G002082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1989741940669 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1989741940669 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3959072990457238316167561 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-209281314883 : Int) * (-209281314883 : Int) * (3959072990457238316167561 : Int) = (43798668759157397303689 : Int) * 1989741940669 * 1989741940669 := by decide +kernel
  have hBridge8 : (q11EdgeS005G002082F03LogY * q11EdgeS005G002082F03LogY) = N3.frac (43798668759157397303689) (3959072990457238316167561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082F03LogY ^ 2) = (q11EdgeS005G002082F03LogY * q11EdgeS005G002082F03LogY) := pow_two q11EdgeS005G002082F03LogY
  have hBridge10 : (q11EdgeS005G002082F03LogY ^ 2) = N3.frac (43798668759157397303689) (3959072990457238316167561) := hBridge9.trans hBridge8
  have hInt11 : (972674528084511399799775163181083344409063665761120974306063599611998928446549594443842468222748512214513098798553578933801 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3959072990457238316167561 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3850889452645129583694820271350690295242185347876275633439549319908622417972864124309361772779034721605221625888896288934412828150238680958842629361 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (161177550986691302319277314482626467904184966686507290345038969626509608815202098903382668558956106316805833297449 : Int) * (43798668759157397303689 : Int) * (3850889452645129583694820271350690295242185347876275633439549319908622417972864124309361772779034721605221625888896288934412828150238680958842629361 : Int) = (7059362167078294879608857089796072329568172621852847017016585185655306898124546553314577601076208299142719453780708729683756288521989361 : Int) * 972674528084511399799775163181083344409063665761120974306063599611998928446549594443842468222748512214513098798553578933801 * 3959072990457238316167561 := by decide +kernel
  have hBridge15 : (q11EdgeS005G002082F03LogP5 * (q11EdgeS005G002082F03LogY ^ 2)) = N3.frac (7059362167078294879608857089796072329568172621852847017016585185655306898124546553314577601076208299142719453780708729683756288521989361) (3850889452645129583694820271350690295242185347876275633439549319908622417972864124309361772779034721605221625888896288934412828150238680958842629361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3850889452645129583694820271350690295242185347876275633439549319908622417972864124309361772779034721605221625888896288934412828150238680958842629361 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3850889452645129583694820271350690295242185347876275633439549319908622417972864124309361772779034721605221625888896288934412828150238680958842629361 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (7059362167078294879608857089796072329568172621852847017016585185655306898124546553314577601076208299142719453780708729683756288521989361 : Int) * 3850889452645129583694820271350690295242185347876275633439549319908622417972864124309361772779034721605221625888896288934412828150238680958842629361 = (7059362167078294879608857089796072329568172621852847017016585185655306898124546553314577601076208299142719453780708729683756288521989361 : Int) * 3850889452645129583694820271350690295242185347876275633439549319908622417972864124309361772779034721605221625888896288934412828150238680958842629361 := by decide +kernel
  have hBridge19 : (q11EdgeS005G002082F03LogP5 * (q11EdgeS005G002082F03LogY ^ 2)) = q11EdgeS005G002082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082F03LogY ^ 2) 5 q11EdgeS005G002082F03LogP5 q11EdgeS005G002082F03LogP6 q11EdgeS005G002082F03LogP5_exact hBridge19
def q11EdgeS005G002082F03LogPositive : QI := ⟨((447308092997 : Rat) / 137438953472), ((894616185995 : Rat) / 274877906944)⟩
theorem q11EdgeS005G002082F03LogPositive_exact : logPos q11EdgeS005G002082F03LogArgument q11EdgeS005G002082F03LogK = q11EdgeS005G002082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G002082F03LogArgument q11EdgeS005G002082F03LogK q11EdgeS005G002082F03LogDown q11EdgeS005G002082F03LogUp q11EdgeS005G002082F03LogY q11EdgeS005G002082F03LogH0 q11EdgeS005G002082F03LogP6 q11EdgeS005G002082F03LogPositive
    q11EdgeS005G002082F03LogDown_exact q11EdgeS005G002082F03LogUp_exact q11EdgeS005G002082F03LogY_exact q11EdgeS005G002082F03LogH0_exact q11EdgeS005G002082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G002082F03LogDown = N3.frac (890230312893) (1099511627776) := by simp only [q11EdgeS005G002082F03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G002082F03LogUp = N3.frac (445115156447) (549755813888) := by simp only [q11EdgeS005G002082F03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G002082F03LogY = N3.frac (-209281314883) (1989741940669) := by simp only [q11EdgeS005G002082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G002082F03LogH0 = N3.frac (483261263245590568684280970687873612106932120987638278651272564842914896790471747123374472196219088389846328657426012344043604) (481473891401833142900888705774636255482486514551754882281501481807939469581042049249702021770260513546183983905284021572231495) := by simp only [q11EdgeS005G002082F03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G002082F03LogP6 = N3.frac (7059362167078294879608857089796072329568172621852847017016585185655306898124546553314577601076208299142719453780708729683756288521989361) (3850889452645129583694820271350690295242185347876275633439549319908622417972864124309361772779034721605221625888896288934412828150238680958842629361) := by simp only [q11EdgeS005G002082F03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (890230312893 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G002082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1989741940669 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-209281314883 : Int) * 1 < (0 : Int) * 1989741940669 := by decide +kernel
  have hBridge16 : q11EdgeS005G002082F03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G002082F03LogY) = N3.frac (209281314883) (1989741940669) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-209281314883) (1989741940669))
  have hInt18 : (1989741940669 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (481473891401833142900888705774636255482486514551754882281501481807939469581042049249702021770260513546183983905284021572231495 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (958008795059338830659737893752808489941290008405830468110390400771728678936265099445394776167131041093084683295025690566768755422223170155 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-209281314883 : Int) * (483261263245590568684280970687873612106932120987638278651272564842914896790471747123374472196219088389846328657426012344043604 : Int) * (958008795059338830659737893752808489941290008405830468110390400771728678936265099445394776167131041093084683295025690566768755422223170155 : Int) = (-101137552604056794366110044838973770525057462279520979544921070191549107946778163783842082365220855599370638967736279925648834418206158332 : Int) * 1989741940669 * 481473891401833142900888705774636255482486514551754882281501481807939469581042049249702021770260513546183983905284021572231495 := by decide +kernel
  have hBridge22 : (q11EdgeS005G002082F03LogY * q11EdgeS005G002082F03LogH0) = N3.frac (-101137552604056794366110044838973770525057462279520979544921070191549107946778163783842082365220855599370638967736279925648834418206158332) (958008795059338830659737893752808489941290008405830468110390400771728678936265099445394776167131041093084683295025690566768755422223170155) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (958008795059338830659737893752808489941290008405830468110390400771728678936265099445394776167131041093084683295025690566768755422223170155 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (958008795059338830659737893752808489941290008405830468110390400771728678936265099445394776167131041093084683295025690566768755422223170155 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-101137552604056794366110044838973770525057462279520979544921070191549107946778163783842082365220855599370638967736279925648834418206158332 : Int) * (958008795059338830659737893752808489941290008405830468110390400771728678936265099445394776167131041093084683295025690566768755422223170155 : Int) = (-202275105208113588732220089677947541050114924559041959089842140383098215893556327567684164730441711198741277935472559851297668836412316664 : Int) * 1 * 958008795059338830659737893752808489941290008405830468110390400771728678936265099445394776167131041093084683295025690566768755422223170155 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G002082F03LogY * q11EdgeS005G002082F03LogH0)) = N3.frac (-202275105208113588732220089677947541050114924559041959089842140383098215893556327567684164730441711198741277935472559851297668836412316664) (958008795059338830659737893752808489941290008405830468110390400771728678936265099445394776167131041093084683295025690566768755422223170155) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1989741940669 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (3850889452645129583694820271350690295242185347876275633439549319908622417972864124309361772779034721605221625888896288934412828150238680958842629361 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (7662276252807903313231915746160483689927970451439937556583966135291721487683685927683556753094158764283307820780019994122830730741664706546598271060922819382509 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (209281314883 : Int) * (7059362167078294879608857089796072329568172621852847017016585185655306898124546553314577601076208299142719453780708729683756288521989361 : Int) * (7662276252807903313231915746160483689927970451439937556583966135291721487683685927683556753094158764283307820780019994122830730741664706546598271060922819382509 : Int) = (1477392596561449886814147796485358819461000085888885363458275223472521297646405229375820462284968708732585328963610268487853128828401854129016959763 : Int) * 1989741940669 * 3850889452645129583694820271350690295242185347876275633439549319908622417972864124309361772779034721605221625888896288934412828150238680958842629361 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G002082F03LogY) * q11EdgeS005G002082F03LogP6) = N3.frac (1477392596561449886814147796485358819461000085888885363458275223472521297646405229375820462284968708732585328963610268487853128828401854129016959763) (7662276252807903313231915746160483689927970451439937556583966135291721487683685927683556753094158764283307820780019994122830730741664706546598271060922819382509) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1989741940669 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1989741940669 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (3959072990457238316167561 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-209281314883 : Int) * (-209281314883 : Int) * (3959072990457238316167561 : Int) = (43798668759157397303689 : Int) * 1989741940669 * 1989741940669 := by decide +kernel
  have hBridge37 : (q11EdgeS005G002082F03LogY * q11EdgeS005G002082F03LogY) = N3.frac (43798668759157397303689) (3959072990457238316167561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G002082F03LogY ^ 2) = (q11EdgeS005G002082F03LogY * q11EdgeS005G002082F03LogY) := pow_two q11EdgeS005G002082F03LogY
  have hBridge39 : (q11EdgeS005G002082F03LogY ^ 2) = N3.frac (43798668759157397303689) (3959072990457238316167561) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (3959072990457238316167561 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (3959072990457238316167561 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 3959072990457238316167561 - (43798668759157397303689 : Int) * 1) * (3959072990457238316167561 : Int) = (3915274321698080918863872 : Int) * 1 * 3959072990457238316167561 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G002082F03LogY ^ 2)) = N3.frac (3915274321698080918863872) (3959072990457238316167561) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (7662276252807903313231915746160483689927970451439937556583966135291721487683685927683556753094158764283307820780019994122830730741664706546598271060922819382509 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (3959072990457238316167561 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (7577509566175249807787744147851504911369607428310419897912632043028041442171692485739990929852409393214136698693009816583550897942695348038876315680362377248768 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (3915274321698080918863872 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1477392596561449886814147796485358819461000085888885363458275223472521297646405229375820462284968708732585328963610268487853128828401854129016959763 : Int) * 3959072990457238316167561 * (7577509566175249807787744147851504911369607428310419897912632043028041442171692485739990929852409393214136698693009816583550897942695348038876315680362377248768 : Int) = (1477392596561449886814147796485358819461000085888885363458275223472521297646405229375820462284968708732585328963610268487853128828401854129016959763 : Int) * 7662276252807903313231915746160483689927970451439937556583966135291721487683685927683556753094158764283307820780019994122830730741664706546598271060922819382509 * (3915274321698080918863872 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G002082F03LogY) * q11EdgeS005G002082F03LogP6) / ((1 : Rat) - (q11EdgeS005G002082F03LogY ^ 2))) = N3.frac (1477392596561449886814147796485358819461000085888885363458275223472521297646405229375820462284968708732585328963610268487853128828401854129016959763) (7577509566175249807787744147851504911369607428310419897912632043028041442171692485739990929852409393214136698693009816583550897942695348038876315680362377248768) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (7577509566175249807787744147851504911369607428310419897912632043028041442171692485739990929852409393214136698693009816583550897942695348038876315680362377248768 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (3788754783087624903893872073925752455684803714155209948956316021514020721085846242869995464926204696607068349346504908291775448971347674019438157840181188624384 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (1477392596561449886814147796485358819461000085888885363458275223472521297646405229375820462284968708732585328963610268487853128828401854129016959763 : Int) * (3788754783087624903893872073925752455684803714155209948956316021514020721085846242869995464926204696607068349346504908291775448971347674019438157840181188624384 : Int) = (1477392596561449886814147796485358819461000085888885363458275223472521297646405229375820462284968708732585328963610268487853128828401854129016959763 : Int) * 1 * 7577509566175249807787744147851504911369607428310419897912632043028041442171692485739990929852409393214136698693009816583550897942695348038876315680362377248768 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G002082F03LogY) * q11EdgeS005G002082F03LogP6) / ((1 : Rat) - (q11EdgeS005G002082F03LogY ^ 2)))) = N3.frac (1477392596561449886814147796485358819461000085888885363458275223472521297646405229375820462284968708732585328963610268487853128828401854129016959763) (3788754783087624903893872073925752455684803714155209948956316021514020721085846242869995464926204696607068349346504908291775448971347674019438157840181188624384) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS005G002082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS005G002082F03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS005G002082F03LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G002082F03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((445115156447 : Int) * 1099511627776 - (890230312893 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G002082F03LogUp - q11EdgeS005G002082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (890230312893 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (890230312893 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (890230312893 : Int) = (1 : Int) * 1099511627776 * (890230312893 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G002082F03LogUp - q11EdgeS005G002082F03LogDown) / q11EdgeS005G002082F03LogDown) = N3.frac (1) (890230312893) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (958008795059338830659737893752808489941290008405830468110390400771728678936265099445394776167131041093084683295025690566768755422223170155 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (3788754783087624903893872073925752455684803714155209948956316021514020721085846242869995464926204696607068349346504908291775448971347674019438157840181188624384 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (625144539209458109142488892197749155187992612835609641577792143549813418979164630073549251712823774940166277642173309868142949080272366213207296043629896123023360 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-202275105208113588732220089677947541050114924559041959089842140383098215893556327567684164730441711198741277935472559851297668836412316664 : Int) * 3788754783087624903893872073925752455684803714155209948956316021514020721085846242869995464926204696607068349346504908291775448971347674019438157840181188624384 - (1477392596561449886814147796485358819461000085888885363458275223472521297646405229375820462284968708732585328963610268487853128828401854129016959763 : Int) * 958008795059338830659737893752808489941290008405830468110390400771728678936265099445394776167131041093084683295025690566768755422223170155) * (625144539209458109142488892197749155187992612835609641577792143549813418979164630073549251712823774940166277642173309868142949080272366213207296043629896123023360 : Int) = (-131993754223594584131996402096856222047138870096418404932457182801011563449461856418275325696345056959838733183041533623993695014274406529443770765991454193888063 : Int) * 958008795059338830659737893752808489941290008405830468110390400771728678936265099445394776167131041093084683295025690566768755422223170155 * 3788754783087624903893872073925752455684803714155209948956316021514020721085846242869995464926204696607068349346504908291775448971347674019438157840181188624384 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G002082F03LogY * q11EdgeS005G002082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G002082F03LogY) * q11EdgeS005G002082F03LogP6) / ((1 : Rat) - (q11EdgeS005G002082F03LogY ^ 2))))) = N3.frac (-131993754223594584131996402096856222047138870096418404932457182801011563449461856418275325696345056959838733183041533623993695014274406529443770765991454193888063) (625144539209458109142488892197749155187992612835609641577792143549813418979164630073549251712823774940166277642173309868142949080272366213207296043629896123023360) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G002082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (625144539209458109142488892197749155187992612835609641577792143549813418979164630073549251712823774940166277642173309868142949080272366213207296043629896123023360 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (11923685821713602240419175952868445495376446015083496886783450003620403651793758965941414865738368510058713486522165486681803685765693020118852539894674227200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-131993754223594584131996402096856222047138870096418404932457182801011563449461856418275325696345056959838733183041533623993695014274406529443770765991454193888063 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 625144539209458109142488892197749155187992612835609641577792143549813418979164630073549251712823774940166277642173309868142949080272366213207296043629896123023360) * (11923685821713602240419175952868445495376446015083496886783450003620403651793758965941414865738368510058713486522165486681803685765693020118852539894674227200000000000000000000 : Int) = (38806764979435267762359335220862701810804928138851339345103422629986890611399271626517848047189792371987257321150450618490846747539122205797495605922510585565683801132458115837 : Int) * 625144539209458109142488892197749155187992612835609641577792143549813418979164630073549251712823774940166277642173309868142949080272366213207296043629896123023360 * 200000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G002082F03LogY * q11EdgeS005G002082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G002082F03LogY) * q11EdgeS005G002082F03LogP6) / ((1 : Rat) - (q11EdgeS005G002082F03LogY ^ 2))))) + ((q11EdgeS005G002082F03LogK : Rat) * L2.lo)) = N3.frac (38806764979435267762359335220862701810804928138851339345103422629986890611399271626517848047189792371987257321150450618490846747539122205797495605922510585565683801132458115837) (11923685821713602240419175952868445495376446015083496886783450003620403651793758965941414865738368510058713486522165486681803685765693020118852539894674227200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (958008795059338830659737893752808489941290008405830468110390400771728678936265099445394776167131041093084683295025690566768755422223170155 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (3788754783087624903893872073925752455684803714155209948956316021514020721085846242869995464926204696607068349346504908291775448971347674019438157840181188624384 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (625144539209458109142488892197749155187992612835609641577792143549813418979164630073549251712823774940166277642173309868142949080272366213207296043629896123023360 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-202275105208113588732220089677947541050114924559041959089842140383098215893556327567684164730441711198741277935472559851297668836412316664 : Int) * 3788754783087624903893872073925752455684803714155209948956316021514020721085846242869995464926204696607068349346504908291775448971347674019438157840181188624384 + (1477392596561449886814147796485358819461000085888885363458275223472521297646405229375820462284968708732585328963610268487853128828401854129016959763 : Int) * 958008795059338830659737893752808489941290008405830468110390400771728678936265099445394776167131041093084683295025690566768755422223170155) * (625144539209458109142488892197749155187992612835609641577792143549813418979164630073549251712823774940166277642173309868142949080272366213207296043629896123023360 : Int) = (-131993754223107044575131123634207553274298701685996274904113850631070332625715924390052011970651036207284693509159780465435703625673414996930398154128878597166273 : Int) * 958008795059338830659737893752808489941290008405830468110390400771728678936265099445394776167131041093084683295025690566768755422223170155 * 3788754783087624903893872073925752455684803714155209948956316021514020721085846242869995464926204696607068349346504908291775448971347674019438157840181188624384 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G002082F03LogY * q11EdgeS005G002082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G002082F03LogY) * q11EdgeS005G002082F03LogP6) / ((1 : Rat) - (q11EdgeS005G002082F03LogY ^ 2))))) = N3.frac (-131993754223107044575131123634207553274298701685996274904113850631070332625715924390052011970651036207284693509159780465435703625673414996930398154128878597166273) (625144539209458109142488892197749155187992612835609641577792143549813418979164630073549251712823774940166277642173309868142949080272366213207296043629896123023360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (625144539209458109142488892197749155187992612835609641577792143549813418979164630073549251712823774940166277642173309868142949080272366213207296043629896123023360 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (890230312893 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (625144539209458109142488892197749155187992612835609641577792143549813418979164630073549251712823774940166277642173309868142949080272366213207296043629896123023360 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-131993754223107044575131123634207553274298701685996274904113850631070332625715924390052011970651036207284693509159780465435703625673414996930398154128878597166273 : Int) * 890230312893 + (1 : Int) * 625144539209458109142488892197749155187992612835609641577792143549813418979164630073549251712823774940166277642173309868142949080272366213207296043629896123023360) * (625144539209458109142488892197749155187992612835609641577792143549813418979164630073549251712823774940166277642173309868142949080272366213207296043629896123023360 : Int) = (-131993754222404816702011511618068211389268261549898314704236797710536231686775012119132922021551659857171060561679677074457885537487544062072487338140967215682753 : Int) * 625144539209458109142488892197749155187992612835609641577792143549813418979164630073549251712823774940166277642173309868142949080272366213207296043629896123023360 * 890230312893 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G002082F03LogY * q11EdgeS005G002082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G002082F03LogY) * q11EdgeS005G002082F03LogP6) / ((1 : Rat) - (q11EdgeS005G002082F03LogY ^ 2))))) + ((q11EdgeS005G002082F03LogUp - q11EdgeS005G002082F03LogDown) / q11EdgeS005G002082F03LogDown)) = N3.frac (-131993754222404816702011511618068211389268261549898314704236797710536231686775012119132922021551659857171060561679677074457885537487544062072487338140967215682753) (625144539209458109142488892197749155187992612835609641577792143549813418979164630073549251712823774940166277642173309868142949080272366213207296043629896123023360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G002082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (625144539209458109142488892197749155187992612835609641577792143549813418979164630073549251712823774940166277642173309868142949080272366213207296043629896123023360 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (11923685821713602240419175952868445495376446015083496886783450003620403651793758965941414865738368510058713486522165486681803685765693020118852539894674227200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-131993754222404816702011511618068211389268261549898314704236797710536231686775012119132922021551659857171060561679677074457885537487544062072487338140967215682753 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 625144539209458109142488892197749155187992612835609641577792143549813418979164630073549251712823774940166277642173309868142949080272366213207296043629896123023360) * (11923685821713602240419175952868445495376446015083496886783450003620403651793758965941414865738368510058713486522165486681803685765693020118852539894674227200000000000000000000 : Int) = (38806764979457960775228418876693758428610085857653006291593907786134911927366369958291443299602382785138720236188101211757079063842332064056925502720679698901700388966208830723 : Int) * 625144539209458109142488892197749155187992612835609641577792143549813418979164630073549251712823774940166277642173309868142949080272366213207296043629896123023360 * 100000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G002082F03LogY * q11EdgeS005G002082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G002082F03LogY) * q11EdgeS005G002082F03LogP6) / ((1 : Rat) - (q11EdgeS005G002082F03LogY ^ 2))))) + ((q11EdgeS005G002082F03LogUp - q11EdgeS005G002082F03LogDown) / q11EdgeS005G002082F03LogDown)) + ((q11EdgeS005G002082F03LogK : Rat) * L2.hi)) = N3.frac (38806764979457960775228418876693758428610085857653006291593907786134911927366369958291443299602382785138720236188101211757079063842332064056925502720679698901700388966208830723) (11923685821713602240419175952868445495376446015083496886783450003620403651793758965941414865738368510058713486522165486681803685765693020118852539894674227200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (11923685821713602240419175952868445495376446015083496886783450003620403651793758965941414865738368510058713486522165486681803685765693020118852539894674227200000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (3578464743976 : Int) * 11923685821713602240419175952868445495376446015083496886783450003620403651793758965941414865738368510058713486522165486681803685765693020118852539894674227200000000000000000000 ≤ (38806764979435267762359335220862701810804928138851339345103422629986890611399271626517848047189792371987257321150450618490846747539122205797495605922510585565683801132458115837 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (38806764979435267762359335220862701810804928138851339345103422629986890611399271626517848047189792371987257321150450618490846747539122205797495605922510585565683801132458115837 : Int) * 1099511627776 < ((3578464743976 : Int)+1) * 11923685821713602240419175952868445495376446015083496886783450003620403651793758965941414865738368510058713486522165486681803685765693020118852539894674227200000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G002082F03LogY * q11EdgeS005G002082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G002082F03LogY) * q11EdgeS005G002082F03LogP6) / ((1 : Rat) - (q11EdgeS005G002082F03LogY ^ 2))))) + ((q11EdgeS005G002082F03LogK : Rat) * L2.lo))) = N3.frac (3578464743976) 1099511627776 := root129_rdn_cert (3578464743976 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (11923685821713602240419175952868445495376446015083496886783450003620403651793758965941414865738368510058713486522165486681803685765693020118852539894674227200000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((3578464743980 : Int)-1) * 11923685821713602240419175952868445495376446015083496886783450003620403651793758965941414865738368510058713486522165486681803685765693020118852539894674227200000000000000000000 < (38806764979457960775228418876693758428610085857653006291593907786134911927366369958291443299602382785138720236188101211757079063842332064056925502720679698901700388966208830723 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (38806764979457960775228418876693758428610085857653006291593907786134911927366369958291443299602382785138720236188101211757079063842332064056925502720679698901700388966208830723 : Int) * 1099511627776 ≤ (3578464743980 : Int) * 11923685821713602240419175952868445495376446015083496886783450003620403651793758965941414865738368510058713486522165486681803685765693020118852539894674227200000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G002082F03LogY * q11EdgeS005G002082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G002082F03LogY) * q11EdgeS005G002082F03LogP6) / ((1 : Rat) - (q11EdgeS005G002082F03LogY ^ 2))))) + ((q11EdgeS005G002082F03LogUp - q11EdgeS005G002082F03LogDown) / q11EdgeS005G002082F03LogDown)) + ((q11EdgeS005G002082F03LogK : Rat) * L2.hi))) = N3.frac (3578464743980) 1099511627776 := root129_rup_cert (3578464743980 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G002082F03LogPositive.lo = N3.frac (447308092997) (137438953472) := by simp only [q11EdgeS005G002082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G002082F03LogPositive.hi = N3.frac (894616185995) (274877906944) := by simp only [q11EdgeS005G002082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (3578464743976 : Int) * 137438953472 = (447308092997 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G002082F03LogY * q11EdgeS005G002082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G002082F03LogY) * q11EdgeS005G002082F03LogP6) / ((1 : Rat) - (q11EdgeS005G002082F03LogY ^ 2))))) + ((q11EdgeS005G002082F03LogK : Rat) * L2.lo))) = q11EdgeS005G002082F03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (3578464743980 : Int) * 274877906944 = (894616185995 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G002082F03LogY * q11EdgeS005G002082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G002082F03LogY) * q11EdgeS005G002082F03LogP6) / ((1 : Rat) - (q11EdgeS005G002082F03LogY ^ 2))))) + ((q11EdgeS005G002082F03LogUp - q11EdgeS005G002082F03LogDown) / q11EdgeS005G002082F03LogDown)) + ((q11EdgeS005G002082F03LogK : Rat) * L2.hi))) = q11EdgeS005G002082F03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G002082F03LogValue : QI := ⟨((447308092997 : Rat) / 137438953472), ((894616185995 : Rat) / 274877906944)⟩
theorem q11EdgeS005G002082F03LogValue_exact : logI q11EdgeS005G002082F03LogArgument = q11EdgeS005G002082F03LogValue := by
  refine q11LogI082_exact q11EdgeS005G002082F03LogArgument q11EdgeS005G002082F03LogK q11EdgeS005G002082F03LogPositive q11EdgeS005G002082F03LogValue q11EdgeS005G002082F03LogK_exact q11EdgeS005G002082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G002082F03LogArgument = N3.frac (6307485714818401993471250351736331827114441) (243446618006775326481245492220636025000000) := by simp only [q11EdgeS005G002082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (243446618006775326481245492220636025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 243446618006775326481245492220636025000000 < (6307485714818401993471250351736331827114441 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G002082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G002082F03LogPositive.lo = N3.frac (447308092997) (137438953472) := by simp only [q11EdgeS005G002082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G002082F03LogPositive.hi = N3.frac (894616185995) (274877906944) := by simp only [q11EdgeS005G002082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G002082F03LogValue.lo = N3.frac (447308092997) (137438953472) := by simp only [q11EdgeS005G002082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G002082F03LogValue.hi = N3.frac (894616185995) (274877906944) := by simp only [q11EdgeS005G002082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (447308092997 : Int) * 137438953472 = (447308092997 : Int) * 137438953472 := by decide +kernel
  have hBridge16 : q11EdgeS005G002082F03LogPositive.lo = q11EdgeS005G002082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (894616185995 : Int) * 274877906944 = (894616185995 : Int) * 274877906944 := by decide +kernel
  have hBridge20 : q11EdgeS005G002082F03LogPositive.hi = q11EdgeS005G002082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G002082F03AtanMagnitude : Rat := ((817246400234740979743 : Rat) / 181493987212500000000)
def q11EdgeS005G002082F03AtanReduced : Rat := ((181493987212500000000 : Rat) / 817246400234740979743)
def q11EdgeS005G002082F03AtanRatio : Rat := ((-91270451384740979743 : Rat) / 3450479588151463918972)
def q11EdgeS005G002082F03AtanDown : Rat := ((-3635470085 : Rat) / 137438953472)
def q11EdgeS005G002082F03AtanUp : Rat := ((-29083760679 : Rat) / 1099511627776)
def q11EdgeS005G002082F03AtanIndex : Nat := 1
theorem q11EdgeS005G002082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G002082F03AtanArgument = q11EdgeS005G002082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS005G002082F03AtanArgument = N3.frac (817246400234740979743) (181493987212500000000) := by simp only [q11EdgeS005G002082F03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (181493987212500000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 181493987212500000000 ≤ (817246400234740979743 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G002082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G002082F03AtanMagnitude = N3.frac (817246400234740979743) (181493987212500000000) := by simp only [q11EdgeS005G002082F03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (181493987212500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (181493987212500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (817246400234740979743 : Int) * 181493987212500000000 = (817246400234740979743 : Int) * 181493987212500000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G002082F03AtanArgument = q11EdgeS005G002082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G002082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS005G002082F03AtanMagnitude = q11EdgeS005G002082F03AtanReduced := by
  have hBridge1 : q11EdgeS005G002082F03AtanMagnitude = N3.frac (817246400234740979743) (181493987212500000000) := by simp only [q11EdgeS005G002082F03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (181493987212500000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 181493987212500000000 < (817246400234740979743 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G002082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (181493987212500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (817246400234740979743 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (817246400234740979743 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 181493987212500000000 * (817246400234740979743 : Int) = (181493987212500000000 : Int) * 1 * (817246400234740979743 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G002082F03AtanMagnitude) = N3.frac (181493987212500000000) (817246400234740979743) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G002082F03AtanReduced = N3.frac (181493987212500000000) (817246400234740979743) := by simp only [q11EdgeS005G002082F03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (817246400234740979743 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (817246400234740979743 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (181493987212500000000 : Int) * 817246400234740979743 = (181493987212500000000 : Int) * 817246400234740979743 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G002082F03AtanMagnitude) = q11EdgeS005G002082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G002082F03AtanIndex_exact : atIdx q11EdgeS005G002082F03AtanReduced = q11EdgeS005G002082F03AtanIndex := by
  have hBridge1 : q11EdgeS005G002082F03AtanReduced = N3.frac (181493987212500000000) (817246400234740979743) := by simp only [q11EdgeS005G002082F03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (817246400234740979743 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 817246400234740979743 ≤ (181493987212500000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G002082F03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (817246400234740979743 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (181493987212500000000 : Int) * 8 < (3 : Int) * 817246400234740979743 := by decide +kernel
  have hBridge25 : q11EdgeS005G002082F03AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G002082F03AtanIndex]
theorem q11EdgeS005G002082F03AtanRatio_exact : (q11EdgeS005G002082F03AtanReduced - (q11EdgeS005G002082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS005G002082F03AtanReduced * ((q11EdgeS005G002082F03AtanIndex : Rat) / 4)) = q11EdgeS005G002082F03AtanRatio := by
  have hBridge1 : q11EdgeS005G002082F03AtanReduced = N3.frac (181493987212500000000) (817246400234740979743) := by simp only [q11EdgeS005G002082F03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G002082F03AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G002082F03AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G002082F03AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G002082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (817246400234740979743 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3268985600938963918972 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((181493987212500000000 : Int) * 4 - (1 : Int) * 817246400234740979743) * (3268985600938963918972 : Int) = (-91270451384740979743 : Int) * 817246400234740979743 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G002082F03AtanReduced - ((q11EdgeS005G002082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (-91270451384740979743) (3268985600938963918972) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (817246400234740979743 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (817246400234740979743 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (181493987212500000000 : Int) * (1 : Int) * (817246400234740979743 : Int) = (45373496803125000000 : Int) * 817246400234740979743 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G002082F03AtanReduced * ((q11EdgeS005G002082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (45373496803125000000) (817246400234740979743) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (817246400234740979743 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (817246400234740979743 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 817246400234740979743 + (45373496803125000000 : Int) * 1) * (817246400234740979743 : Int) = (862619897037865979743 : Int) * 1 * 817246400234740979743 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G002082F03AtanReduced * ((q11EdgeS005G002082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (862619897037865979743) (817246400234740979743) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3268985600938963918972 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (817246400234740979743 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3450479588151463918972 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (862619897037865979743 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-91270451384740979743 : Int) * 817246400234740979743 * (3450479588151463918972 : Int) = (-91270451384740979743 : Int) * 3268985600938963918972 * (862619897037865979743 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G002082F03AtanReduced - ((q11EdgeS005G002082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G002082F03AtanReduced * ((q11EdgeS005G002082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-91270451384740979743) (3450479588151463918972) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G002082F03AtanRatio = N3.frac (-91270451384740979743) (3450479588151463918972) := by simp only [q11EdgeS005G002082F03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (3450479588151463918972 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (3450479588151463918972 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-91270451384740979743 : Int) * 3450479588151463918972 = (-91270451384740979743 : Int) * 3450479588151463918972 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G002082F03AtanReduced - ((q11EdgeS005G002082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G002082F03AtanReduced * ((q11EdgeS005G002082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G002082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G002082F03AtanDown_exact : rdn q11EdgeS005G002082F03AtanRatio = q11EdgeS005G002082F03AtanDown := by
  have hBridge1 : q11EdgeS005G002082F03AtanRatio = N3.frac (-91270451384740979743) (3450479588151463918972) := by simp only [q11EdgeS005G002082F03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (3450479588151463918972 : Nat) := by decide +kernel
  have hInt3 : (-29083760680 : Int) * 3450479588151463918972 ≤ (-91270451384740979743 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-91270451384740979743 : Int) * 1099511627776 < ((-29083760680 : Int)+1) * 3450479588151463918972 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G002082F03AtanRatio) = N3.frac (-29083760680) 1099511627776 := root129_rdn_cert (-29083760680 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G002082F03AtanDown = N3.frac (-3635470085) (137438953472) := by simp only [q11EdgeS005G002082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-29083760680 : Int) * 137438953472 = (-3635470085 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G002082F03AtanRatio) = q11EdgeS005G002082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G002082F03AtanUp_exact : rup q11EdgeS005G002082F03AtanRatio = q11EdgeS005G002082F03AtanUp := by
  have hBridge1 : q11EdgeS005G002082F03AtanRatio = N3.frac (-91270451384740979743) (3450479588151463918972) := by simp only [q11EdgeS005G002082F03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (3450479588151463918972 : Nat) := by decide +kernel
  have hInt3 : ((-29083760679 : Int)-1) * 3450479588151463918972 < (-91270451384740979743 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-91270451384740979743 : Int) * 1099511627776 ≤ (-29083760679 : Int) * 3450479588151463918972 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G002082F03AtanRatio) = N3.frac (-29083760679) 1099511627776 := root129_rup_cert (-29083760679 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G002082F03AtanUp = N3.frac (-29083760679) (1099511627776) := by simp only [q11EdgeS005G002082F03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-29083760679 : Int) * 1099511627776 = (-29083760679 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G002082F03AtanRatio) = q11EdgeS005G002082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G002082F03AtanH0 : Rat := ((1666212435607301871372008648845054953762003020306365286962496257188571815993619726013374697267933601513774803292857 : Rat) / (693 * 2 ^ 370))
def q11EdgeS005G002082F03AtanH1 : Rat := ((29397366587999919807856675986902439784525683258867676536537922422160075033363346768016697951 : Rat) / (693 * 2 ^ 296))
def q11EdgeS005G002082F03AtanH2 : Rat := ((4668477681126380923637290632255462607791585498532651148483048128802797 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS005G002082F03AtanH3 : Rat := ((35305167939438753633594953475756600514785709519 : Rat) / (693 * 2 ^ 148))
def q11EdgeS005G002082F03AtanH4 : Rat := ((207665175461614020237599 : Rat) / (99 * 2 ^ 74))
def q11EdgeS005G002082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G002082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G002082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G002082F03AtanP1 : Rat := ((13216642738929907225 : Rat) / (1 * 2 ^ 74))
def q11EdgeS005G002082F03AtanP2 : Rat := ((174679645288508639789484691547107200625 : Rat) / (1 * 2 ^ 148))
def q11EdgeS005G002082F03AtanP3 : Rat := ((2308678465541219493138172090913408661744466724960712015625 : Rat) / (1 * 2 ^ 222))
def q11EdgeS005G002082F03AtanP4 : Rat := ((30512978478119198638957356537945002526705040116068398507932552725724000390625 : Rat) / (1 * 2 ^ 296))
def q11EdgeS005G002082F03AtanP5 : Rat := ((403279135445958637733027777404484251399503864020260348499003650742947916147407260850395009765625 : Rat) / (1 * 2 ^ 370))
def q11EdgeS005G002082F03AtanP6 : Rat := ((5329996257253759802585544891264357421228740733981428424426563445277512280789106996671013087132528701966250244140625 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS005G002082F03AtanH6_exact : hsum (-q11EdgeS005G002082F03AtanDown ^ 2) 6 0 = q11EdgeS005G002082F03AtanH6 := by
  have hBridge1 : q11EdgeS005G002082F03AtanDown = N3.frac (-3635470085) (137438953472) := by simp only [q11EdgeS005G002082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3635470085 : Int) * (-3635470085 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (13216642738929907225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G002082F03AtanDown * q11EdgeS005G002082F03AtanDown) = N3.frac (13216642738929907225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082F03AtanDown ^ 2) = (q11EdgeS005G002082F03AtanDown * q11EdgeS005G002082F03AtanDown) := pow_two q11EdgeS005G002082F03AtanDown
  have hBridge8 : (q11EdgeS005G002082F03AtanDown ^ 2) = N3.frac (13216642738929907225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G002082F03AtanDown ^ 2)) = N3.frac (-13216642738929907225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13216642738929907225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G002082F03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G002082F03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G002082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G002082F03AtanH5_exact : hsum (-q11EdgeS005G002082F03AtanDown ^ 2) 5 1 = q11EdgeS005G002082F03AtanH5 := by
  have hBridge1 : q11EdgeS005G002082F03AtanDown = N3.frac (-3635470085) (137438953472) := by simp only [q11EdgeS005G002082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3635470085 : Int) * (-3635470085 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (13216642738929907225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G002082F03AtanDown * q11EdgeS005G002082F03AtanDown) = N3.frac (13216642738929907225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082F03AtanDown ^ 2) = (q11EdgeS005G002082F03AtanDown * q11EdgeS005G002082F03AtanDown) := pow_two q11EdgeS005G002082F03AtanDown
  have hBridge8 : (q11EdgeS005G002082F03AtanDown ^ 2) = N3.frac (13216642738929907225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G002082F03AtanDown ^ 2)) = N3.frac (-13216642738929907225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13216642738929907225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G002082F03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G002082F03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G002082F03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G002082F03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-13216642738929907225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G002082F03AtanDown ^ 2)) * q11EdgeS005G002082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G002082F03AtanDown ^ 2)) * q11EdgeS005G002082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G002082F03AtanDown ^ 2)) * q11EdgeS005G002082F03AtanH6)) = q11EdgeS005G002082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G002082F03AtanDown ^ 2) 5 0 q11EdgeS005G002082F03AtanH6 q11EdgeS005G002082F03AtanH5 q11EdgeS005G002082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_dc7811c4c99f7c6e : q11EdgeS005G002082F03AtanH4 = N3.frac (207665175461614020237599) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS005G002082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082F03AtanH4_exact : hsum (-q11EdgeS005G002082F03AtanDown ^ 2) 4 2 = q11EdgeS005G002082F03AtanH4 := by
  have hBridge1 : q11EdgeS005G002082F03AtanDown = N3.frac (-3635470085) (137438953472) := by simp only [q11EdgeS005G002082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3635470085 : Int) * (-3635470085 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (13216642738929907225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G002082F03AtanDown * q11EdgeS005G002082F03AtanDown) = N3.frac (13216642738929907225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082F03AtanDown ^ 2) = (q11EdgeS005G002082F03AtanDown * q11EdgeS005G002082F03AtanDown) := pow_two q11EdgeS005G002082F03AtanDown
  have hBridge8 : (q11EdgeS005G002082F03AtanDown ^ 2) = N3.frac (13216642738929907225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G002082F03AtanDown ^ 2)) = N3.frac (-13216642738929907225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13216642738929907225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G002082F03AtanH4 = N3.frac (207665175461614020237599) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_dc7811c4c99f7c6e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G002082F03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G002082F03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-13216642738929907225 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-13216642738929907225 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G002082F03AtanDown ^ 2)) * q11EdgeS005G002082F03AtanH5) = N3.frac (-13216642738929907225) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-13216642738929907225 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207665175461614020237599 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G002082F03AtanDown ^ 2)) * q11EdgeS005G002082F03AtanH5)) = N3.frac (207665175461614020237599) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207665175461614020237599 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207665175461614020237599 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G002082F03AtanDown ^ 2)) * q11EdgeS005G002082F03AtanH5)) = q11EdgeS005G002082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G002082F03AtanDown ^ 2) 4 1 q11EdgeS005G002082F03AtanH5 q11EdgeS005G002082F03AtanH4 q11EdgeS005G002082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_9c9d4435c065ea61 : q11EdgeS005G002082F03AtanH3 = N3.frac (35305167939438753633594953475756600514785709519) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS005G002082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082F03AtanH3_exact : hsum (-q11EdgeS005G002082F03AtanDown ^ 2) 3 3 = q11EdgeS005G002082F03AtanH3 := by
  have hBridge1 : q11EdgeS005G002082F03AtanDown = N3.frac (-3635470085) (137438953472) := by simp only [q11EdgeS005G002082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3635470085 : Int) * (-3635470085 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (13216642738929907225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G002082F03AtanDown * q11EdgeS005G002082F03AtanDown) = N3.frac (13216642738929907225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082F03AtanDown ^ 2) = (q11EdgeS005G002082F03AtanDown * q11EdgeS005G002082F03AtanDown) := pow_two q11EdgeS005G002082F03AtanDown
  have hBridge8 : (q11EdgeS005G002082F03AtanDown ^ 2) = N3.frac (13216642738929907225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G002082F03AtanDown ^ 2)) = N3.frac (-13216642738929907225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13216642738929907225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G002082F03AtanH3 = N3.frac (35305167939438753633594953475756600514785709519) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_9c9d4435c065ea61
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G002082F03AtanH4 = N3.frac (207665175461614020237599) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_dc7811c4c99f7c6e
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-13216642738929907225 : Int) * (207665175461614020237599 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-2744636433393346085374895445486301526752775 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G002082F03AtanDown ^ 2)) * q11EdgeS005G002082F03AtanH4) = N3.frac (-2744636433393346085374895445486301526752775) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-2744636433393346085374895445486301526752775 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35305167939438753633594953475756600514785709519 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G002082F03AtanDown ^ 2)) * q11EdgeS005G002082F03AtanH4)) = N3.frac (35305167939438753633594953475756600514785709519) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35305167939438753633594953475756600514785709519 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35305167939438753633594953475756600514785709519 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G002082F03AtanDown ^ 2)) * q11EdgeS005G002082F03AtanH4)) = q11EdgeS005G002082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G002082F03AtanDown ^ 2) 3 2 q11EdgeS005G002082F03AtanH4 q11EdgeS005G002082F03AtanH3 q11EdgeS005G002082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_45dc256ea167e5c7 : q11EdgeS005G002082F03AtanH2 = N3.frac (4668477681126380923637290632255462607791585498532651148483048128802797) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS005G002082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082F03AtanH2_exact : hsum (-q11EdgeS005G002082F03AtanDown ^ 2) 2 4 = q11EdgeS005G002082F03AtanH2 := by
  have hBridge1 : q11EdgeS005G002082F03AtanDown = N3.frac (-3635470085) (137438953472) := by simp only [q11EdgeS005G002082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3635470085 : Int) * (-3635470085 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (13216642738929907225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G002082F03AtanDown * q11EdgeS005G002082F03AtanDown) = N3.frac (13216642738929907225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082F03AtanDown ^ 2) = (q11EdgeS005G002082F03AtanDown * q11EdgeS005G002082F03AtanDown) := pow_two q11EdgeS005G002082F03AtanDown
  have hBridge8 : (q11EdgeS005G002082F03AtanDown ^ 2) = N3.frac (13216642738929907225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G002082F03AtanDown ^ 2)) = N3.frac (-13216642738929907225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13216642738929907225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G002082F03AtanH2 = N3.frac (4668477681126380923637290632255462607791585498532651148483048128802797) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_45dc256ea167e5c7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G002082F03AtanH3 = N3.frac (35305167939438753633594953475756600514785709519) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_9c9d4435c065ea61
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-13216642738929907225 : Int) * (35305167939438753633594953475756600514785709519 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-466615791493484157753946314137681283209954534500606773630469374775 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G002082F03AtanDown ^ 2)) * q11EdgeS005G002082F03AtanH3) = N3.frac (-466615791493484157753946314137681283209954534500606773630469374775) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-466615791493484157753946314137681283209954534500606773630469374775 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4668477681126380923637290632255462607791585498532651148483048128802797 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G002082F03AtanDown ^ 2)) * q11EdgeS005G002082F03AtanH3)) = N3.frac (4668477681126380923637290632255462607791585498532651148483048128802797) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4668477681126380923637290632255462607791585498532651148483048128802797 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4668477681126380923637290632255462607791585498532651148483048128802797 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G002082F03AtanDown ^ 2)) * q11EdgeS005G002082F03AtanH3)) = q11EdgeS005G002082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G002082F03AtanDown ^ 2) 2 3 q11EdgeS005G002082F03AtanH3 q11EdgeS005G002082F03AtanH2 q11EdgeS005G002082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_3277581229a20fc8 : q11EdgeS005G002082F03AtanH1 = N3.frac (29397366587999919807856675986902439784525683258867676536537922422160075033363346768016697951) (((693 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS005G002082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082F03AtanH1_exact : hsum (-q11EdgeS005G002082F03AtanDown ^ 2) 1 5 = q11EdgeS005G002082F03AtanH1 := by
  have hBridge1 : q11EdgeS005G002082F03AtanDown = N3.frac (-3635470085) (137438953472) := by simp only [q11EdgeS005G002082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3635470085 : Int) * (-3635470085 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (13216642738929907225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G002082F03AtanDown * q11EdgeS005G002082F03AtanDown) = N3.frac (13216642738929907225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082F03AtanDown ^ 2) = (q11EdgeS005G002082F03AtanDown * q11EdgeS005G002082F03AtanDown) := pow_two q11EdgeS005G002082F03AtanDown
  have hBridge8 : (q11EdgeS005G002082F03AtanDown ^ 2) = N3.frac (13216642738929907225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G002082F03AtanDown ^ 2)) = N3.frac (-13216642738929907225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13216642738929907225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G002082F03AtanH1 = N3.frac (29397366587999919807856675986902439784525683258867676536537922422160075033363346768016697951) (((693 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_3277581229a20fc8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G002082F03AtanH2 = N3.frac (4668477681126380923637290632255462607791585498532651148483048128802797) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_45dc256ea167e5c7
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-13216642738929907225 : Int) * (4668477681126380923637290632255462607791585498532651148483048128802797 : Int) * (((693 * 2 ^ 296 : Nat) : Int) : Int) = (-12340320329223062644008639507957415654891674684278082021355315393804981969826927506101665 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G002082F03AtanDown ^ 2)) * q11EdgeS005G002082F03AtanH2) = N3.frac (-12340320329223062644008639507957415654891674684278082021355315393804981969826927506101665) (((693 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 296 : Nat) : Int) + (-12340320329223062644008639507957415654891674684278082021355315393804981969826927506101665 : Int) * 3) * (((693 * 2 ^ 296 : Nat) : Int) : Int) = (29397366587999919807856675986902439784525683258867676536537922422160075033363346768016697951 : Int) * 3 * ((693 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G002082F03AtanDown ^ 2)) * q11EdgeS005G002082F03AtanH2)) = N3.frac (29397366587999919807856675986902439784525683258867676536537922422160075033363346768016697951) (((693 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (29397366587999919807856675986902439784525683258867676536537922422160075033363346768016697951 : Int) * ((693 * 2 ^ 296 : Nat) : Int) = (29397366587999919807856675986902439784525683258867676536537922422160075033363346768016697951 : Int) * ((693 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G002082F03AtanDown ^ 2)) * q11EdgeS005G002082F03AtanH2)) = q11EdgeS005G002082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G002082F03AtanDown ^ 2) 1 4 q11EdgeS005G002082F03AtanH2 q11EdgeS005G002082F03AtanH1 q11EdgeS005G002082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f0ba08d8e1551233 : q11EdgeS005G002082F03AtanH0 = N3.frac (1666212435607301871372008648845054953762003020306365286962496257188571815993619726013374697267933601513774803292857) (((693 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS005G002082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082F03AtanH0_exact : hsum (-q11EdgeS005G002082F03AtanDown ^ 2) 0 6 = q11EdgeS005G002082F03AtanH0 := by
  have hBridge1 : q11EdgeS005G002082F03AtanDown = N3.frac (-3635470085) (137438953472) := by simp only [q11EdgeS005G002082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3635470085 : Int) * (-3635470085 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (13216642738929907225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G002082F03AtanDown * q11EdgeS005G002082F03AtanDown) = N3.frac (13216642738929907225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082F03AtanDown ^ 2) = (q11EdgeS005G002082F03AtanDown * q11EdgeS005G002082F03AtanDown) := pow_two q11EdgeS005G002082F03AtanDown
  have hBridge8 : (q11EdgeS005G002082F03AtanDown ^ 2) = N3.frac (13216642738929907225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G002082F03AtanDown ^ 2)) = N3.frac (-13216642738929907225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13216642738929907225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G002082F03AtanH0 = N3.frac (1666212435607301871372008648845054953762003020306365286962496257188571815993619726013374697267933601513774803292857) (((693 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_f0ba08d8e1551233
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G002082F03AtanH1 = N3.frac (29397366587999919807856675986902439784525683258867676536537922422160075033363346768016697951) (((693 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_3277581229a20fc8
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-13216642738929907225 : Int) * (29397366587999919807856675986902439784525683258867676536537922422160075033363346768016697951 : Int) * (((693 * 2 ^ 370 : Nat) : Int) : Int) = (-388534491658949801659246015755859648657338240543559527260049521772738916510092938656950353846582756183277595975 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G002082F03AtanDown ^ 2)) * q11EdgeS005G002082F03AtanH1) = N3.frac (-388534491658949801659246015755859648657338240543559527260049521772738916510092938656950353846582756183277595975) (((693 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 370 : Nat) : Int) + (-388534491658949801659246015755859648657338240543559527260049521772738916510092938656950353846582756183277595975 : Int) * 1) * (((693 * 2 ^ 370 : Nat) : Int) : Int) = (1666212435607301871372008648845054953762003020306365286962496257188571815993619726013374697267933601513774803292857 : Int) * 1 * ((693 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G002082F03AtanDown ^ 2)) * q11EdgeS005G002082F03AtanH1)) = N3.frac (1666212435607301871372008648845054953762003020306365286962496257188571815993619726013374697267933601513774803292857) (((693 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1666212435607301871372008648845054953762003020306365286962496257188571815993619726013374697267933601513774803292857 : Int) * ((693 * 2 ^ 370 : Nat) : Int) = (1666212435607301871372008648845054953762003020306365286962496257188571815993619726013374697267933601513774803292857 : Int) * ((693 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G002082F03AtanDown ^ 2)) * q11EdgeS005G002082F03AtanH1)) = q11EdgeS005G002082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G002082F03AtanDown ^ 2) 0 5 q11EdgeS005G002082F03AtanH1 q11EdgeS005G002082F03AtanH0 q11EdgeS005G002082F03AtanH1_exact hBridge33
theorem q11EdgeS005G002082F03AtanP0_exact : (q11EdgeS005G002082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G002082F03AtanP0 := by
  have hBridge1 : q11EdgeS005G002082F03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G002082F03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G002082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_13068f0db60ffe94 : q11EdgeS005G002082F03AtanP1 = N3.frac (13216642738929907225) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS005G002082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082F03AtanP1_exact : (q11EdgeS005G002082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G002082F03AtanP1 := by
  have hBridge1 : q11EdgeS005G002082F03AtanP1 = N3.frac (13216642738929907225) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_13068f0db60ffe94
  have hBridge2 : q11EdgeS005G002082F03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G002082F03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G002082F03AtanDown = N3.frac (-3635470085) (137438953472) := by simp only [q11EdgeS005G002082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3635470085 : Int) * (-3635470085 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (13216642738929907225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G002082F03AtanDown * q11EdgeS005G002082F03AtanDown) = N3.frac (13216642738929907225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082F03AtanDown ^ 2) = (q11EdgeS005G002082F03AtanDown * q11EdgeS005G002082F03AtanDown) := pow_two q11EdgeS005G002082F03AtanDown
  have hBridge10 : (q11EdgeS005G002082F03AtanDown ^ 2) = N3.frac (13216642738929907225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (13216642738929907225 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (13216642738929907225 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G002082F03AtanP0 * (q11EdgeS005G002082F03AtanDown ^ 2)) = N3.frac (13216642738929907225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13216642738929907225 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (13216642738929907225 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G002082F03AtanP0 * (q11EdgeS005G002082F03AtanDown ^ 2)) = q11EdgeS005G002082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082F03AtanDown ^ 2) 0 q11EdgeS005G002082F03AtanP0 q11EdgeS005G002082F03AtanP1 q11EdgeS005G002082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_54d0f194484e1d9c : q11EdgeS005G002082F03AtanP2 = N3.frac (174679645288508639789484691547107200625) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS005G002082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082F03AtanP2_exact : (q11EdgeS005G002082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G002082F03AtanP2 := by
  have hBridge1 : q11EdgeS005G002082F03AtanP2 = N3.frac (174679645288508639789484691547107200625) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_54d0f194484e1d9c
  have hBridge2 : q11EdgeS005G002082F03AtanP1 = N3.frac (13216642738929907225) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_13068f0db60ffe94
  have hBridge3 : q11EdgeS005G002082F03AtanDown = N3.frac (-3635470085) (137438953472) := by simp only [q11EdgeS005G002082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3635470085 : Int) * (-3635470085 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (13216642738929907225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G002082F03AtanDown * q11EdgeS005G002082F03AtanDown) = N3.frac (13216642738929907225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082F03AtanDown ^ 2) = (q11EdgeS005G002082F03AtanDown * q11EdgeS005G002082F03AtanDown) := pow_two q11EdgeS005G002082F03AtanDown
  have hBridge10 : (q11EdgeS005G002082F03AtanDown ^ 2) = N3.frac (13216642738929907225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13216642738929907225 : Int) * (13216642738929907225 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (174679645288508639789484691547107200625 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G002082F03AtanP1 * (q11EdgeS005G002082F03AtanDown ^ 2)) = N3.frac (174679645288508639789484691547107200625) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (174679645288508639789484691547107200625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (174679645288508639789484691547107200625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G002082F03AtanP1 * (q11EdgeS005G002082F03AtanDown ^ 2)) = q11EdgeS005G002082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082F03AtanDown ^ 2) 1 q11EdgeS005G002082F03AtanP1 q11EdgeS005G002082F03AtanP2 q11EdgeS005G002082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_b8ba7bb882b5a8b6 : q11EdgeS005G002082F03AtanP3 = N3.frac (2308678465541219493138172090913408661744466724960712015625) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS005G002082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082F03AtanP3_exact : (q11EdgeS005G002082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G002082F03AtanP3 := by
  have hBridge1 : q11EdgeS005G002082F03AtanP3 = N3.frac (2308678465541219493138172090913408661744466724960712015625) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_b8ba7bb882b5a8b6
  have hBridge2 : q11EdgeS005G002082F03AtanP2 = N3.frac (174679645288508639789484691547107200625) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_54d0f194484e1d9c
  have hBridge3 : q11EdgeS005G002082F03AtanDown = N3.frac (-3635470085) (137438953472) := by simp only [q11EdgeS005G002082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3635470085 : Int) * (-3635470085 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (13216642738929907225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G002082F03AtanDown * q11EdgeS005G002082F03AtanDown) = N3.frac (13216642738929907225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082F03AtanDown ^ 2) = (q11EdgeS005G002082F03AtanDown * q11EdgeS005G002082F03AtanDown) := pow_two q11EdgeS005G002082F03AtanDown
  have hBridge10 : (q11EdgeS005G002082F03AtanDown ^ 2) = N3.frac (13216642738929907225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (174679645288508639789484691547107200625 : Int) * (13216642738929907225 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (2308678465541219493138172090913408661744466724960712015625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G002082F03AtanP2 * (q11EdgeS005G002082F03AtanDown ^ 2)) = N3.frac (2308678465541219493138172090913408661744466724960712015625) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2308678465541219493138172090913408661744466724960712015625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (2308678465541219493138172090913408661744466724960712015625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G002082F03AtanP2 * (q11EdgeS005G002082F03AtanDown ^ 2)) = q11EdgeS005G002082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082F03AtanDown ^ 2) 2 q11EdgeS005G002082F03AtanP2 q11EdgeS005G002082F03AtanP3 q11EdgeS005G002082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_fdbff663c9a074fc : q11EdgeS005G002082F03AtanP4 = N3.frac (30512978478119198638957356537945002526705040116068398507932552725724000390625) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS005G002082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082F03AtanP4_exact : (q11EdgeS005G002082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G002082F03AtanP4 := by
  have hBridge1 : q11EdgeS005G002082F03AtanP4 = N3.frac (30512978478119198638957356537945002526705040116068398507932552725724000390625) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_fdbff663c9a074fc
  have hBridge2 : q11EdgeS005G002082F03AtanP3 = N3.frac (2308678465541219493138172090913408661744466724960712015625) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_b8ba7bb882b5a8b6
  have hBridge3 : q11EdgeS005G002082F03AtanDown = N3.frac (-3635470085) (137438953472) := by simp only [q11EdgeS005G002082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3635470085 : Int) * (-3635470085 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (13216642738929907225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G002082F03AtanDown * q11EdgeS005G002082F03AtanDown) = N3.frac (13216642738929907225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082F03AtanDown ^ 2) = (q11EdgeS005G002082F03AtanDown * q11EdgeS005G002082F03AtanDown) := pow_two q11EdgeS005G002082F03AtanDown
  have hBridge10 : (q11EdgeS005G002082F03AtanDown ^ 2) = N3.frac (13216642738929907225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2308678465541219493138172090913408661744466724960712015625 : Int) * (13216642738929907225 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (30512978478119198638957356537945002526705040116068398507932552725724000390625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G002082F03AtanP3 * (q11EdgeS005G002082F03AtanDown ^ 2)) = N3.frac (30512978478119198638957356537945002526705040116068398507932552725724000390625) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (30512978478119198638957356537945002526705040116068398507932552725724000390625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (30512978478119198638957356537945002526705040116068398507932552725724000390625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G002082F03AtanP3 * (q11EdgeS005G002082F03AtanDown ^ 2)) = q11EdgeS005G002082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082F03AtanDown ^ 2) 3 q11EdgeS005G002082F03AtanP3 q11EdgeS005G002082F03AtanP4 q11EdgeS005G002082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ff4c304df3d1fa1e : q11EdgeS005G002082F03AtanP5 = N3.frac (403279135445958637733027777404484251399503864020260348499003650742947916147407260850395009765625) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS005G002082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082F03AtanP5_exact : (q11EdgeS005G002082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G002082F03AtanP5 := by
  have hBridge1 : q11EdgeS005G002082F03AtanP5 = N3.frac (403279135445958637733027777404484251399503864020260348499003650742947916147407260850395009765625) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_ff4c304df3d1fa1e
  have hBridge2 : q11EdgeS005G002082F03AtanP4 = N3.frac (30512978478119198638957356537945002526705040116068398507932552725724000390625) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_fdbff663c9a074fc
  have hBridge3 : q11EdgeS005G002082F03AtanDown = N3.frac (-3635470085) (137438953472) := by simp only [q11EdgeS005G002082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3635470085 : Int) * (-3635470085 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (13216642738929907225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G002082F03AtanDown * q11EdgeS005G002082F03AtanDown) = N3.frac (13216642738929907225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082F03AtanDown ^ 2) = (q11EdgeS005G002082F03AtanDown * q11EdgeS005G002082F03AtanDown) := pow_two q11EdgeS005G002082F03AtanDown
  have hBridge10 : (q11EdgeS005G002082F03AtanDown ^ 2) = N3.frac (13216642738929907225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (30512978478119198638957356537945002526705040116068398507932552725724000390625 : Int) * (13216642738929907225 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (403279135445958637733027777404484251399503864020260348499003650742947916147407260850395009765625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G002082F03AtanP4 * (q11EdgeS005G002082F03AtanDown ^ 2)) = N3.frac (403279135445958637733027777404484251399503864020260348499003650742947916147407260850395009765625) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (403279135445958637733027777404484251399503864020260348499003650742947916147407260850395009765625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (403279135445958637733027777404484251399503864020260348499003650742947916147407260850395009765625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G002082F03AtanP4 * (q11EdgeS005G002082F03AtanDown ^ 2)) = q11EdgeS005G002082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082F03AtanDown ^ 2) 4 q11EdgeS005G002082F03AtanP4 q11EdgeS005G002082F03AtanP5 q11EdgeS005G002082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_01f7f518793743fb : q11EdgeS005G002082F03AtanP6 = N3.frac (5329996257253759802585544891264357421228740733981428424426563445277512280789106996671013087132528701966250244140625) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS005G002082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082F03AtanP6_exact : (q11EdgeS005G002082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G002082F03AtanP6 := by
  have hBridge1 : q11EdgeS005G002082F03AtanP6 = N3.frac (5329996257253759802585544891264357421228740733981428424426563445277512280789106996671013087132528701966250244140625) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_01f7f518793743fb
  have hBridge2 : q11EdgeS005G002082F03AtanP5 = N3.frac (403279135445958637733027777404484251399503864020260348499003650742947916147407260850395009765625) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_ff4c304df3d1fa1e
  have hBridge3 : q11EdgeS005G002082F03AtanDown = N3.frac (-3635470085) (137438953472) := by simp only [q11EdgeS005G002082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3635470085 : Int) * (-3635470085 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (13216642738929907225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G002082F03AtanDown * q11EdgeS005G002082F03AtanDown) = N3.frac (13216642738929907225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082F03AtanDown ^ 2) = (q11EdgeS005G002082F03AtanDown * q11EdgeS005G002082F03AtanDown) := pow_two q11EdgeS005G002082F03AtanDown
  have hBridge10 : (q11EdgeS005G002082F03AtanDown ^ 2) = N3.frac (13216642738929907225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (403279135445958637733027777404484251399503864020260348499003650742947916147407260850395009765625 : Int) * (13216642738929907225 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (5329996257253759802585544891264357421228740733981428424426563445277512280789106996671013087132528701966250244140625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G002082F03AtanP5 * (q11EdgeS005G002082F03AtanDown ^ 2)) = N3.frac (5329996257253759802585544891264357421228740733981428424426563445277512280789106996671013087132528701966250244140625) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5329996257253759802585544891264357421228740733981428424426563445277512280789106996671013087132528701966250244140625 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (5329996257253759802585544891264357421228740733981428424426563445277512280789106996671013087132528701966250244140625 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G002082F03AtanP5 * (q11EdgeS005G002082F03AtanDown ^ 2)) = q11EdgeS005G002082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082F03AtanDown ^ 2) 5 q11EdgeS005G002082F03AtanP5 q11EdgeS005G002082F03AtanP6 q11EdgeS005G002082F03AtanP5_exact hBridge19
def q11EdgeS005G002082F03AtanSeries : QI := ⟨((-114422287530437384107929992894698322347556373804999301157574567645104597793064983940638750980012279912746233486279173359661677414340624511624308605 : Rat) / (693 * 2 ^ 481)), ((-114422287526502233825107417934008893218121931779541906433225921970859838383729397414611149877126375116407196820297239378059026839150400904271730819 : Rat) / (693 * 2 ^ 481))⟩
def q11EdgeS005G002082F03AtanShifted : QI := ⟨((450867437612252652745164700895395455843773854593009802973638971251694353592243244413289188111432839374209188884767816270069067707341494124581832067743174687096671 : Rat) / (330448150634765625 * 2 ^ 481)), ((450867437614129078627254345299885621361020210387174485230282151968071640235994946539844216818409870650584256206389679504425800470755287100016497544820175842410657 : Rat) / (330448150634765625 * 2 ^ 481))⟩
def q11EdgeS005G002082F03AtanPositive : QI := ⟨((2789924256185330659768384873613047569578949134444742237480504869857910716298774053748769460464432326688281074077144447927852552422330522814665244469237494288645983 : Rat) / (330448150634765625 * 2 ^ 481)), ((2789924256187207085660790278369524537275281445287690528411596915095633260737599244935823597557459093867172373552768500493329585780394273397686510474772836955291809 : Rat) / (330448150634765625 * 2 ^ 481))⟩
def q11EdgeS005G002082F03AtanValue : QI := ⟨((1486828917899 : Rat) / 1099511627776), ((1486828917901 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_2b7f993109267d31 : q11EdgeS005G002082F03AtanSeries.lo = N3.frac (-114422287530437384107929992894698322347556373804999301157574567645104597793064983940638750980012279912746233486279173359661677414340624511624308605) (((693 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G002082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c75c98f738a34227 : q11EdgeS005G002082F03AtanSeries.hi = N3.frac (-114422287526502233825107417934008893218121931779541906433225921970859838383729397414611149877126375116407196820297239378059026839150400904271730819) (((693 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G002082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082F03AtanSeries_exact : atser q11EdgeS005G002082F03AtanRatio = q11EdgeS005G002082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G002082F03AtanRatio q11EdgeS005G002082F03AtanDown q11EdgeS005G002082F03AtanUp q11EdgeS005G002082F03AtanH0 q11EdgeS005G002082F03AtanP6 q11EdgeS005G002082F03AtanSeries
    q11EdgeS005G002082F03AtanDown_exact q11EdgeS005G002082F03AtanUp_exact q11EdgeS005G002082F03AtanH0_exact q11EdgeS005G002082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G002082F03AtanDown = N3.frac (-3635470085) (137438953472) := by simp only [q11EdgeS005G002082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G002082F03AtanUp = N3.frac (-29083760679) (1099511627776) := by simp only [q11EdgeS005G002082F03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G002082F03AtanH0 = N3.frac (1666212435607301871372008648845054953762003020306365286962496257188571815993619726013374697267933601513774803292857) (((693 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_f0ba08d8e1551233
  have hBridge7 : q11EdgeS005G002082F03AtanP6 = N3.frac (5329996257253759802585544891264357421228740733981428424426563445277512280789106996671013087132528701966250244140625) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_01f7f518793743fb
  have hInt8 : 0 < (137438953472 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-3635470085 : Int) * 1 < (0 : Int) * 137438953472 := by decide +kernel
  have hBridge11 : q11EdgeS005G002082F03AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (-3635470085 : Int) * (1666212435607301871372008648845054953762003020306365286962496257188571815993619726013374697267933601513774803292857 : Int) * (((693 * 2 ^ 407 : Nat) : Int) : Int) = (-6057465464905334760937455349237467084582820190003438535834595659933519040918929064787520021813503838069639012797941117682845 : Int) * 137438953472 * ((693 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G002082F03AtanDown * q11EdgeS005G002082F03AtanH0) = N3.frac (-6057465464905334760937455349237467084582820190003438535834595659933519040918929064787520021813503838069639012797941117682845) (((693 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G002082F03AtanDown) = N3.frac (3635470085) (137438953472) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-3635470085) (137438953472))
  have hInt18 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (3635470085 : Int) * (5329996257253759802585544891264357421228740733981428424426563445277512280789106996671013087132528701966250244140625 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (19377041946408008016075254105616149231624830880610425982571454684660930420028918680261662664913806526402183442197188720703125 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G002082F03AtanDown) * q11EdgeS005G002082F03AtanP6) = N3.frac (19377041946408008016075254105616149231624830880610425982571454684660930420028918680261662664913806526402183442197188720703125) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (19377041946408008016075254105616149231624830880610425982571454684660930420028918680261662664913806526402183442197188720703125 : Int) * 1 * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (1490541688185231385851942623508934556278833144662340460197804206512379263079147590789358666531831271261706418630552978515625 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G002082F03AtanDown) * q11EdgeS005G002082F03AtanP6) / (13 : Rat)) = N3.frac (1490541688185231385851942623508934556278833144662340460197804206512379263079147590789358666531831271261706418630552978515625) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((693 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt32 : (((693 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt33 : ((-6057465464905334760937455349237467084582820190003438535834595659933519040918929064787520021813503838069639012797941117682845 : Int) * ((1 * 2 ^ 481 : Nat) : Int) - (1490541688185231385851942623508934556278833144662340460197804206512379263079147590789358666531831271261706418630552978515625 : Int) * ((693 * 2 ^ 407 : Nat) : Int)) * (((693 * 2 ^ 481 : Nat) : Int) : Int) = (-114422287530437384107929992894698322347556373804999301157574567645104597793064983940638750980012279912746233486279173359661677414340624511624308605 : Int) * ((693 * 2 ^ 407 : Nat) : Int) * ((1 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G002082F03AtanDown * q11EdgeS005G002082F03AtanH0) - (((-q11EdgeS005G002082F03AtanDown) * q11EdgeS005G002082F03AtanP6) / (13 : Rat))) = N3.frac (-114422287530437384107929992894698322347556373804999301157574567645104597793064983940638750980012279912746233486279173359661677414340624511624308605) (((693 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((693 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt36 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt37 : (((693 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt38 : ((-6057465464905334760937455349237467084582820190003438535834595659933519040918929064787520021813503838069639012797941117682845 : Int) * ((1 * 2 ^ 481 : Nat) : Int) + (1490541688185231385851942623508934556278833144662340460197804206512379263079147590789358666531831271261706418630552978515625 : Int) * ((693 * 2 ^ 407 : Nat) : Int)) * (((693 * 2 ^ 481 : Nat) : Int) : Int) = (-114422287530437384105864102114873591646765581328815917862572104906602593915230827310412593321384581351912182374466055217692952318118678083401652355 : Int) * ((693 * 2 ^ 407 : Nat) : Int) * ((1 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G002082F03AtanDown * q11EdgeS005G002082F03AtanH0) + (((-q11EdgeS005G002082F03AtanDown) * q11EdgeS005G002082F03AtanP6) / (13 : Rat))) = N3.frac (-114422287530437384105864102114873591646765581328815917862572104906602593915230827310412593321384581351912182374466055217692952318118678083401652355) (((693 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-29083760679 : Int) * 137438953472 - (-3635470085 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := by decide +kernel
  have hBridge44 : (q11EdgeS005G002082F03AtanUp - q11EdgeS005G002082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((693 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((693 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt48 : ((-114422287530437384105864102114873591646765581328815917862572104906602593915230827310412593321384581351912182374466055217692952318118678083401652355 : Int) * 1099511627776 + (1 : Int) * ((693 * 2 ^ 481 : Nat) : Int)) * (((693 * 2 ^ 481 : Nat) : Int) : Int) = (-114422287526502233825107417934008893218121931779541906433225921970859838383729397414611149877126375116407196820297239378059026839150400904271730819 : Int) * ((693 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G002082F03AtanDown * q11EdgeS005G002082F03AtanH0) + (((-q11EdgeS005G002082F03AtanDown) * q11EdgeS005G002082F03AtanP6) / (13 : Rat))) + (q11EdgeS005G002082F03AtanUp - q11EdgeS005G002082F03AtanDown)) = N3.frac (-114422287526502233825107417934008893218121931779541906433225921970859838383729397414611149877126375116407196820297239378059026839150400904271730819) (((693 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G002082F03AtanSeries.lo = N3.frac (-114422287530437384107929992894698322347556373804999301157574567645104597793064983940638750980012279912746233486279173359661677414340624511624308605) (((693 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_2b7f993109267d31
  have hBridge53 : q11EdgeS005G002082F03AtanSeries.hi = N3.frac (-114422287526502233825107417934008893218121931779541906433225921970859838383729397414611149877126375116407196820297239378059026839150400904271730819) (((693 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_c75c98f738a34227
  have hInt54 : (((693 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt55 : (((693 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt56 : (-114422287530437384107929992894698322347556373804999301157574567645104597793064983940638750980012279912746233486279173359661677414340624511624308605 : Int) * ((693 * 2 ^ 481 : Nat) : Int) = (-114422287530437384107929992894698322347556373804999301157574567645104597793064983940638750980012279912746233486279173359661677414340624511624308605 : Int) * ((693 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G002082F03AtanDown * q11EdgeS005G002082F03AtanH0) - (((-q11EdgeS005G002082F03AtanDown) * q11EdgeS005G002082F03AtanP6) / (13 : Rat))) = q11EdgeS005G002082F03AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((693 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt59 : (((693 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt60 : (-114422287526502233825107417934008893218121931779541906433225921970859838383729397414611149877126375116407196820297239378059026839150400904271730819 : Int) * ((693 * 2 ^ 481 : Nat) : Int) = (-114422287526502233825107417934008893218121931779541906433225921970859838383729397414611149877126375116407196820297239378059026839150400904271730819 : Int) * ((693 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G002082F03AtanDown * q11EdgeS005G002082F03AtanH0) + (((-q11EdgeS005G002082F03AtanDown) * q11EdgeS005G002082F03AtanP6) / (13 : Rat))) + (q11EdgeS005G002082F03AtanUp - q11EdgeS005G002082F03AtanDown)) = q11EdgeS005G002082F03AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_f76108f5d0d3e072 : q11EdgeS005G002082F03AtanShifted.lo = N3.frac (450867437612252652745164700895395455843773854593009802973638971251694353592243244413289188111432839374209188884767816270069067707341494124581832067743174687096671) (((330448150634765625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G002082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7f3a3c4f6d6233aa : q11EdgeS005G002082F03AtanShifted.hi = N3.frac (450867437614129078627254345299885621361020210387174485230282151968071640235994946539844216818409870650584256206389679504425800470755287100016497544820175842410657) (((330448150634765625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G002082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082F03AtanShifted_exact : atanS q11EdgeS005G002082F03AtanReduced = q11EdgeS005G002082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G002082F03AtanReduced q11EdgeS005G002082F03AtanRatio q11EdgeS005G002082F03AtanIndex q11EdgeS005G002082F03AtanSeries q11EdgeS005G002082F03AtanShifted
    q11EdgeS005G002082F03AtanIndex_exact q11EdgeS005G002082F03AtanRatio_exact q11EdgeS005G002082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G002082F03AtanSeries.lo = N3.frac (-114422287530437384107929992894698322347556373804999301157574567645104597793064983940638750980012279912746233486279173359661677414340624511624308605) (((693 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_2b7f993109267d31
  have hBridge9 : q11EdgeS005G002082F03AtanSeries.hi = N3.frac (-114422287526502233825107417934008893218121931779541906433225921970859838383729397414611149877126375116407196820297239378059026839150400904271730819) (((693 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_c75c98f738a34227
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((693 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt12 : (((330448150634765625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt13 : ((244978663126864154172 : Int) * ((693 * 2 ^ 481 : Nat) : Int) + (-114422287530437384107929992894698322347556373804999301157574567645104597793064983940638750980012279912746233486279173359661677414340624511624308605 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 481 : Nat) : Int) : Int) = (450867437612252652745164700895395455843773854593009802973638971251694353592243244413289188111432839374209188884767816270069067707341494124581832067743174687096671 : Int) * 1000000000000000000000 * ((693 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G002082F03AtanSeries.lo) = N3.frac (450867437612252652745164700895395455843773854593009802973638971251694353592243244413289188111432839374209188884767816270069067707341494124581832067743174687096671) (((330448150634765625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((693 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt17 : (((330448150634765625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt18 : ((244978663126864154174 : Int) * ((693 * 2 ^ 481 : Nat) : Int) + (-114422287526502233825107417934008893218121931779541906433225921970859838383729397414611149877126375116407196820297239378059026839150400904271730819 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 481 : Nat) : Int) : Int) = (450867437614129078627254345299885621361020210387174485230282151968071640235994946539844216818409870650584256206389679504425800470755287100016497544820175842410657 : Int) * 1000000000000000000000 * ((693 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G002082F03AtanSeries.hi) = N3.frac (450867437614129078627254345299885621361020210387174485230282151968071640235994946539844216818409870650584256206389679504425800470755287100016497544820175842410657) (((330448150634765625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G002082F03AtanShifted.lo = N3.frac (450867437612252652745164700895395455843773854593009802973638971251694353592243244413289188111432839374209188884767816270069067707341494124581832067743174687096671) (((330448150634765625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_f76108f5d0d3e072
  have hBridge21 : q11EdgeS005G002082F03AtanShifted.hi = N3.frac (450867437614129078627254345299885621361020210387174485230282151968071640235994946539844216818409870650584256206389679504425800470755287100016497544820175842410657) (((330448150634765625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_7f3a3c4f6d6233aa
  have hInt22 : (((330448150634765625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt23 : (((330448150634765625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt24 : (450867437612252652745164700895395455843773854593009802973638971251694353592243244413289188111432839374209188884767816270069067707341494124581832067743174687096671 : Int) * ((330448150634765625 * 2 ^ 481 : Nat) : Int) = (450867437612252652745164700895395455843773854593009802973638971251694353592243244413289188111432839374209188884767816270069067707341494124581832067743174687096671 : Int) * ((330448150634765625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G002082F03AtanSeries.lo) = q11EdgeS005G002082F03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((330448150634765625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt27 : (((330448150634765625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt28 : (450867437614129078627254345299885621361020210387174485230282151968071640235994946539844216818409870650584256206389679504425800470755287100016497544820175842410657 : Int) * ((330448150634765625 * 2 ^ 481 : Nat) : Int) = (450867437614129078627254345299885621361020210387174485230282151968071640235994946539844216818409870650584256206389679504425800470755287100016497544820175842410657 : Int) * ((330448150634765625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G002082F03AtanSeries.hi) = q11EdgeS005G002082F03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G002082F03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_83f8943ca97af6af : q11EdgeS005G002082F03AtanPositive.lo = N3.frac (2789924256185330659768384873613047569578949134444742237480504869857910716298774053748769460464432326688281074077144447927852552422330522814665244469237494288645983) (((330448150634765625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G002082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_73802bdb85c41652 : q11EdgeS005G002082F03AtanPositive.hi = N3.frac (2789924256187207085660790278369524537275281445287690528411596915095633260737599244935823597557459093867172373552768500493329585780394273397686510474772836955291809) (((330448150634765625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G002082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082F03AtanPositive_exact : atanP q11EdgeS005G002082F03AtanMagnitude = q11EdgeS005G002082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G002082F03AtanMagnitude q11EdgeS005G002082F03AtanReduced q11EdgeS005G002082F03AtanShifted q11EdgeS005G002082F03AtanPositive
    q11EdgeS005G002082F03AtanReduced_exact q11EdgeS005G002082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G002082F03AtanMagnitude = N3.frac (817246400234740979743) (181493987212500000000) := by simp only [q11EdgeS005G002082F03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (181493987212500000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 181493987212500000000 < (817246400234740979743 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G002082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G002082F03AtanShifted.lo = N3.frac (450867437612252652745164700895395455843773854593009802973638971251694353592243244413289188111432839374209188884767816270069067707341494124581832067743174687096671) (((330448150634765625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_f76108f5d0d3e072
  have hBridge24 : q11EdgeS005G002082F03AtanShifted.hi = N3.frac (450867437614129078627254345299885621361020210387174485230282151968071640235994946539844216818409870650584256206389679504425800470755287100016497544820175842410657) (((330448150634765625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_7f3a3c4f6d6233aa
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((330448150634765625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt32 : (((330448150634765625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt33 : ((157079632679489661923 : Int) * ((330448150634765625 * 2 ^ 481 : Nat) : Int) - (450867437614129078627254345299885621361020210387174485230282151968071640235994946539844216818409870650584256206389679504425800470755287100016497544820175842410657 : Int) * 100000000000000000000) * (((330448150634765625 * 2 ^ 481 : Nat) : Int) : Int) = (2789924256185330659768384873613047569578949134444742237480504869857910716298774053748769460464432326688281074077144447927852552422330522814665244469237494288645983 : Int) * 100000000000000000000 * ((330448150634765625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G002082F03AtanShifted.hi) = N3.frac (2789924256185330659768384873613047569578949134444742237480504869857910716298774053748769460464432326688281074077144447927852552422330522814665244469237494288645983) (((330448150634765625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((330448150634765625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt42 : (((330448150634765625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt43 : ((314159265358979323847 : Int) * ((330448150634765625 * 2 ^ 481 : Nat) : Int) - (450867437612252652745164700895395455843773854593009802973638971251694353592243244413289188111432839374209188884767816270069067707341494124581832067743174687096671 : Int) * 200000000000000000000) * (((330448150634765625 * 2 ^ 481 : Nat) : Int) : Int) = (2789924256187207085660790278369524537275281445287690528411596915095633260737599244935823597557459093867172373552768500493329585780394273397686510474772836955291809 : Int) * 200000000000000000000 * ((330448150634765625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G002082F03AtanShifted.lo) = N3.frac (2789924256187207085660790278369524537275281445287690528411596915095633260737599244935823597557459093867172373552768500493329585780394273397686510474772836955291809) (((330448150634765625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G002082F03AtanPositive.lo = N3.frac (2789924256185330659768384873613047569578949134444742237480504869857910716298774053748769460464432326688281074077144447927852552422330522814665244469237494288645983) (((330448150634765625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_83f8943ca97af6af
  have hBridge46 : q11EdgeS005G002082F03AtanPositive.hi = N3.frac (2789924256187207085660790278369524537275281445287690528411596915095633260737599244935823597557459093867172373552768500493329585780394273397686510474772836955291809) (((330448150634765625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_73802bdb85c41652
  have hInt47 : (((330448150634765625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt48 : (((330448150634765625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt49 : (2789924256185330659768384873613047569578949134444742237480504869857910716298774053748769460464432326688281074077144447927852552422330522814665244469237494288645983 : Int) * ((330448150634765625 * 2 ^ 481 : Nat) : Int) = (2789924256185330659768384873613047569578949134444742237480504869857910716298774053748769460464432326688281074077144447927852552422330522814665244469237494288645983 : Int) * ((330448150634765625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G002082F03AtanShifted.hi) = q11EdgeS005G002082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((330448150634765625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt52 : (((330448150634765625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt53 : (2789924256187207085660790278369524537275281445287690528411596915095633260737599244935823597557459093867172373552768500493329585780394273397686510474772836955291809 : Int) * ((330448150634765625 * 2 ^ 481 : Nat) : Int) = (2789924256187207085660790278369524537275281445287690528411596915095633260737599244935823597557459093867172373552768500493329585780394273397686510474772836955291809 : Int) * ((330448150634765625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G002082F03AtanShifted.lo) = q11EdgeS005G002082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G002082F03AtanValue_exact : atanI q11EdgeS005G002082F03AtanArgument = q11EdgeS005G002082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G002082F03AtanArgument q11EdgeS005G002082F03AtanMagnitude q11EdgeS005G002082F03AtanPositive q11EdgeS005G002082F03AtanValue
    q11EdgeS005G002082F03AtanMagnitude_exact q11EdgeS005G002082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G002082F03AtanArgument = N3.frac (817246400234740979743) (181493987212500000000) := by simp only [q11EdgeS005G002082F03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (181493987212500000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 181493987212500000000 ≤ (817246400234740979743 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G002082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G002082F03AtanPositive.lo = N3.frac (2789924256185330659768384873613047569578949134444742237480504869857910716298774053748769460464432326688281074077144447927852552422330522814665244469237494288645983) (((330448150634765625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_83f8943ca97af6af
  have hBridge10 : q11EdgeS005G002082F03AtanPositive.hi = N3.frac (2789924256187207085660790278369524537275281445287690528411596915095633260737599244935823597557459093867172373552768500493329585780394273397686510474772836955291809) (((330448150634765625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_73802bdb85c41652
  have hInt11 : 0 < ((330448150634765625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt12 : (1486828917899 : Int) * ((330448150634765625 * 2 ^ 481 : Nat) : Int) ≤ (2789924256185330659768384873613047569578949134444742237480504869857910716298774053748769460464432326688281074077144447927852552422330522814665244469237494288645983 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 90062322787736710360235252055980460640360412068179922905756211210157963955703468656247415523103394974189264192402790053512152699305409983466502840647963333623808 rfl
  have hInt13 : (2789924256185330659768384873613047569578949134444742237480504869857910716298774053748769460464432326688281074077144447927852552422330522814665244469237494288645983 : Int) * 1099511627776 < ((1486828917899 : Int)+1) * ((330448150634765625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1973089747609623725456955757700741274249412492200871636108941600889663713254243711846999015277334471249870854737588731463807952992362892282901497159352036666376191 rfl
  have hBridge14 : (rdn q11EdgeS005G002082F03AtanPositive.lo) = N3.frac (1486828917899) 1099511627776 := root129_rdn_cert (1486828917899 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((330448150634765625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt16 : ((1486828917901 : Int)-1) * ((330448150634765625 * 2 ^ 481 : Nat) : Int) < (2789924256187207085660790278369524537275281445287690528411596915095633260737599244935823597557459093867172373552768500493329585780394273397686510474772836955291809 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 90062339750076294437167873146166685704277560441361672504402114095518701938060261541922504324409602157426414947853038004317906125018321487556544542344650669686783 rfl
  have hInt17 : (2789924256187207085660790278369524537275281445287690528411596915095633260737599244935823597557459093867172373552768500493329585780394273397686510474772836955291809 : Int) * 1099511627776 ≤ (1486828917901 : Int) * ((330448150634765625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1973089730647284141380023136610555049185495343827689886510295698004302975271886918961323926476028264066633703982138483513002199566649980778811455457655349330313216 rfl
  have hBridge18 : (rup q11EdgeS005G002082F03AtanPositive.hi) = N3.frac (1486828917901) 1099511627776 := root129_rup_cert (1486828917901 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G002082F03AtanValue.lo = N3.frac (1486828917899) (1099511627776) := by simp only [q11EdgeS005G002082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G002082F03AtanValue.hi = N3.frac (1486828917901) (1099511627776) := by simp only [q11EdgeS005G002082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1486828917899 : Int) * 1099511627776 = (1486828917899 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G002082F03AtanPositive.lo) = q11EdgeS005G002082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1486828917901 : Int) * 1099511627776 = (1486828917901 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G002082F03AtanPositive.hi) = q11EdgeS005G002082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G002082F03 : EV := ⟨⟨((5068000013623 : Rat) / 1099511627776), ((1267000003409 : Rat) / 274877906944)⟩, ⟨((447308092997 : Rat) / 274877906944), ((894616185995 : Rat) / 549755813888)⟩, ⟨((1486828917899 : Rat) / 1099511627776), ((1486828917901 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G002082F03AtU_exact : edge q11EdgeS005G002082F03U q11EdgeS005G002082Y = q11EdgeS005G002082F03 := by
  refine q11Edge082_exact q11EdgeS005G002082F03U q11EdgeS005G002082Y q11EdgeS005G002082F03LogArgument q11EdgeS005G002082F03AtanArgument q11EdgeS005G002082F03LogValue q11EdgeS005G002082F03AtanValue q11EdgeS005G002082F03
    q11EdgeS005G002082F03LogArgument_exact q11EdgeS005G002082F03AtanArgument_exact q11EdgeS005G002082F03LogValue_exact q11EdgeS005G002082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G002082F03U = N3.frac (2451739200704222939229) (493403098902687605000) := by simp only [q11EdgeS005G002082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 493403098902687605000 ≤ (2451739200704222939229 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G002082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (98680619780537521 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 98680619780537521 ≤ (108896392327500000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G002082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G002082F03LogValue.lo = N3.frac (447308092997) (137438953472) := by simp only [q11EdgeS005G002082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G002082F03LogValue.hi = N3.frac (894616185995) (274877906944) := by simp only [q11EdgeS005G002082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (447308092997 : Int) * (274877906944 : Int) = (447308092997 : Int) * 2 * 137438953472 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082F03LogValue.lo) = N3.frac (447308092997) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (894616185995 : Int) * (549755813888 : Int) = (894616185995 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082F03LogValue.hi) = N3.frac (894616185995) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G002082F03AtanValue.lo = N3.frac (1486828917899) (1099511627776) := by simp only [q11EdgeS005G002082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G002082F03AtanValue.hi = N3.frac (1486828917901) (1099511627776) := by simp only [q11EdgeS005G002082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((447308092997 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (172430186053 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082F03LogValue.lo) - (1 : Rat)) = N3.frac (172430186053) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (493403098902687605000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (135625611106054191998692229120000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (2451739200704222939229 : Int) * (172430186053 : Int) * (135625611106054191998692229120000 : Int) = (422753846530862670034046982373137 : Int) * 493403098902687605000 * 274877906944 := by decide +kernel
  have hBridge47 : (q11EdgeS005G002082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082F03LogValue.lo) - (1 : Rat))) = N3.frac (422753846530862670034046982373137) (135625611106054191998692229120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (98680619780537521 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (3390640277651354799967305728 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (108896392327500000 : Int) * (1486828917899 : Int) * (3390640277651354799967305728 : Int) = (5059697036481305969372578125 : Int) * 98680619780537521 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G002082Y * q11EdgeS005G002082F03AtanValue.lo) = N3.frac (5059697036481305969372578125) (3390640277651354799967305728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (135625611106054191998692229120000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (3390640277651354799967305728 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (135625611106054191998692229120000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((422753846530862670034046982373137 : Int) * 3390640277651354799967305728 + (5059697036481305969372578125 : Int) * 135625611106054191998692229120000) * (135625611106054191998692229120000 : Int) = (625141727990114908808950107373137 : Int) * 135625611106054191998692229120000 * 3390640277651354799967305728 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G002082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G002082Y * q11EdgeS005G002082F03AtanValue.lo)) = N3.frac (625141727990114908808950107373137) (135625611106054191998692229120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((894616185995 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (344860372107 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082F03LogValue.hi) - (1 : Rat)) = N3.frac (344860372107) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (493403098902687605000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (271251222212108383997384458240000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (2451739200704222939229 : Int) * (344860372107 : Int) * (271251222212108383997384458240000 : Int) = (845507693064177079268798187685503 : Int) * 493403098902687605000 * 549755813888 := by decide +kernel
  have hBridge67 : (q11EdgeS005G002082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082F03LogValue.hi) - (1 : Rat))) = N3.frac (845507693064177079268798187685503) (271251222212108383997384458240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (98680619780537521 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (3390640277651354799967305728 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (108896392327500000 : Int) * (1486828917901 : Int) * (3390640277651354799967305728 : Int) = (5059697036488111993893046875 : Int) * 98680619780537521 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G002082Y * q11EdgeS005G002082F03AtanValue.hi) = N3.frac (5059697036488111993893046875) (3390640277651354799967305728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (271251222212108383997384458240000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (3390640277651354799967305728 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (271251222212108383997384458240000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((845507693064177079268798187685503 : Int) * 3390640277651354799967305728 + (5059697036488111993893046875 : Int) * 271251222212108383997384458240000) * (271251222212108383997384458240000 : Int) = (1250283455983226038780241937685503 : Int) * 271251222212108383997384458240000 * 3390640277651354799967305728 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G002082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G002082Y * q11EdgeS005G002082F03AtanValue.hi)) = N3.frac (1250283455983226038780241937685503) (271251222212108383997384458240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (135625611106054191998692229120000 : Nat) := by decide +kernel
  have hInt79 : (5068000013623 : Int) * 135625611106054191998692229120000 ≤ (625141727990114908808950107373137 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (625141727990114908808950107373137 : Int) * 1099511627776 < ((5068000013623 : Int)+1) * 135625611106054191998692229120000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G002082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G002082Y * q11EdgeS005G002082F03AtanValue.lo))) = N3.frac (5068000013623) 1099511627776 := root129_rdn_cert (5068000013623 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (271251222212108383997384458240000 : Nat) := by decide +kernel
  have hInt83 : ((5068000013636 : Int)-1) * 271251222212108383997384458240000 < (1250283455983226038780241937685503 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (1250283455983226038780241937685503 : Int) * 1099511627776 ≤ (5068000013636 : Int) * 271251222212108383997384458240000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G002082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G002082Y * q11EdgeS005G002082F03AtanValue.hi))) = N3.frac (5068000013636) 1099511627776 := root129_rup_cert (5068000013636 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G002082F03.g.lo = N3.frac (5068000013623) (1099511627776) := by simp only [q11EdgeS005G002082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (5068000013623 : Int) * 1099511627776 = (5068000013623 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G002082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G002082Y * q11EdgeS005G002082F03AtanValue.lo))) = q11EdgeS005G002082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G002082F03.g.hi = N3.frac (1267000003409) (274877906944) := by simp only [q11EdgeS005G002082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (5068000013636 : Int) * 274877906944 = (1267000003409 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G002082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G002082Y * q11EdgeS005G002082F03AtanValue.hi))) = q11EdgeS005G002082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G002082F03.l.lo = N3.frac (447308092997) (274877906944) := by simp only [q11EdgeS005G002082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (447308092997 : Int) * 274877906944 = (447308092997 : Int) * 274877906944 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082F03LogValue.lo) = q11EdgeS005G002082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G002082F03.l.hi = N3.frac (894616185995) (549755813888) := by simp only [q11EdgeS005G002082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (894616185995 : Int) * 549755813888 = (894616185995 : Int) * 549755813888 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082F03LogValue.hi) = q11EdgeS005G002082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G002082F03.a.lo = N3.frac (1486828917899) (1099511627776) := by simp only [q11EdgeS005G002082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1486828917899 : Int) * 1099511627776 = (1486828917899 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G002082F03AtanValue.lo = q11EdgeS005G002082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G002082F03.a.hi = N3.frac (1486828917901) (1099511627776) := by simp only [q11EdgeS005G002082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (1486828917901 : Int) * 1099511627776 = (1486828917901 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G002082F03AtanValue.hi = q11EdgeS005G002082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G002082F03_exact : edge (q11EdgeS005G002082X + frequencyEdge 3) q11EdgeS005G002082Y = q11EdgeS005G002082F03 := by
  rw [q11EdgeS005G002082F03U_exact]
  exact q11EdgeS005G002082F03AtU_exact

end Li2Lean.P0.Q11Data
end
