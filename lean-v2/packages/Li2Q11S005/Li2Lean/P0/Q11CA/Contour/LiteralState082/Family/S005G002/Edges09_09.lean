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

def q11EdgeS005G002082F00U : Rat := ((971529903996160124229 : Rat) / 493403098902687605000)
def q11EdgeS005G002082F00LogArgument : Rat := ((1240330960907408129403077882677936712844441 : Rat) / 243446618006775326481245492220636025000000)
def q11EdgeS005G002082F00AtanArgument : Rat := ((323843301332053374743 : Rat) / 181493987212500000000)
theorem q11EdgeS005G002082F00U_exact : q11EdgeS005G002082X + frequencyEdge 0 = q11EdgeS005G002082F00U := by
  have hBridge1 : q11EdgeS005G002082X = N3.frac (724828354544816321729) (493403098902687605000) := by simp only [q11EdgeS005G002082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (493403098902687605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (493403098902687605000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((724828354544816321729 : Int) * 2 + (1 : Int) * 493403098902687605000) * (493403098902687605000 : Int) = (971529903996160124229 : Int) * 493403098902687605000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G002082X + frequencyEdge 0) = N3.frac (971529903996160124229) (493403098902687605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G002082F00U = N3.frac (971529903996160124229) (493403098902687605000) := by simp only [q11EdgeS005G002082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (493403098902687605000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (493403098902687605000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (971529903996160124229 : Int) * 493403098902687605000 = (971529903996160124229 : Int) * 493403098902687605000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G002082X + frequencyEdge 0) = q11EdgeS005G002082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G002082F00LogArgument_exact : q11EdgeS005G002082F00U ^ 2 + q11EdgeS005G002082Y ^ 2 = q11EdgeS005G002082F00LogArgument := by
  have hBridge1 : q11EdgeS005G002082F00U = N3.frac (971529903996160124229) (493403098902687605000) := by simp only [q11EdgeS005G002082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (493403098902687605000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (493403098902687605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (243446618006775326481245492220636025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (971529903996160124229 : Int) * (971529903996160124229 : Int) * (243446618006775326481245492220636025000000 : Int) = (943870354358788107721671632677936712844441 : Int) * 493403098902687605000 * 493403098902687605000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G002082F00U * q11EdgeS005G002082F00U) = N3.frac (943870354358788107721671632677936712844441) (243446618006775326481245492220636025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082F00U ^ 2) = (q11EdgeS005G002082F00U * q11EdgeS005G002082F00U) := pow_two q11EdgeS005G002082F00U
  have hBridge8 : (q11EdgeS005G002082F00U ^ 2) = N3.frac (943870354358788107721671632677936712844441) (243446618006775326481245492220636025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((943870354358788107721671632677936712844441 : Int) * 9737864720271013059249819688825441 + (11858424261944800867256250000000000 : Int) * 243446618006775326481245492220636025000000) * (243446618006775326481245492220636025000000 : Int) = (1240330960907408129403077882677936712844441 : Int) * 243446618006775326481245492220636025000000 * 9737864720271013059249819688825441 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G002082F00U ^ 2) + (q11EdgeS005G002082Y ^ 2)) = N3.frac (1240330960907408129403077882677936712844441) (243446618006775326481245492220636025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G002082F00LogArgument = N3.frac (1240330960907408129403077882677936712844441) (243446618006775326481245492220636025000000) := by simp only [q11EdgeS005G002082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (243446618006775326481245492220636025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (243446618006775326481245492220636025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1240330960907408129403077882677936712844441 : Int) * 243446618006775326481245492220636025000000 = (1240330960907408129403077882677936712844441 : Int) * 243446618006775326481245492220636025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G002082F00U ^ 2) + (q11EdgeS005G002082Y ^ 2)) = q11EdgeS005G002082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G002082F00AtanArgument_exact : q11EdgeS005G002082F00U / q11EdgeS005G002082Y = q11EdgeS005G002082F00AtanArgument := by
  have hBridge1 : q11EdgeS005G002082F00U = N3.frac (971529903996160124229) (493403098902687605000) := by simp only [q11EdgeS005G002082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G002082Y = N3.frac (108896392327500000) (98680619780537521) := by simp only [q11EdgeS005G002082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (493403098902687605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (98680619780537521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (181493987212500000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (108896392327500000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (971529903996160124229 : Int) * 98680619780537521 * (181493987212500000000 : Int) = (323843301332053374743 : Int) * 493403098902687605000 * (108896392327500000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G002082F00U / q11EdgeS005G002082Y) = N3.frac (323843301332053374743) (181493987212500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G002082F00AtanArgument = N3.frac (323843301332053374743) (181493987212500000000) := by simp only [q11EdgeS005G002082F00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (181493987212500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (181493987212500000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (323843301332053374743 : Int) * 181493987212500000000 = (323843301332053374743 : Int) * 181493987212500000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G002082F00U / q11EdgeS005G002082Y) = q11EdgeS005G002082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G002082F00LogK : Int := 2
def q11EdgeS005G002082F00LogDown : Rat := ((700234780921 : Rat) / 549755813888)
def q11EdgeS005G002082F00LogUp : Rat := ((1400469561843 : Rat) / 1099511627776)
def q11EdgeS005G002082F00LogY : Rat := ((150478967033 : Rat) / 1249990594809)
theorem q11EdgeS005G002082F00LogK_exact : logRed q11EdgeS005G002082F00LogArgument = q11EdgeS005G002082F00LogK := by
  have hBridge1 : q11EdgeS005G002082F00LogArgument = N3.frac (1240330960907408129403077882677936712844441) (243446618006775326481245492220636025000000) := by simp only [q11EdgeS005G002082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (243446618006775326481245492220636025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (111182426079330660136864848125290834245161 : Int) * 1240330960907408129403077882677936712844441 + (-566460961766801431438584721695226474169738 : Int) * 243446618006775326481245492220636025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G002082F00LogArgument.num = (1240330960907408129403077882677936712844441 : Int) ∧ q11EdgeS005G002082F00LogArgument.den = (243446618006775326481245492220636025000000 : Nat) := N3.canonical hInt2 (111182426079330660136864848125290834245161) (-566460961766801431438584721695226474169738) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 1240330960907408129403077882677936712844441 := by decide +kernel
  have hInt6 : (1240330960907408129403077882677936712844441 : Nat) < 2 ^ (139 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 1240330960907408129403077882677936712844441 = 139 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 137 ≤ 243446618006775326481245492220636025000000 := by decide +kernel
  have hInt9 : (243446618006775326481245492220636025000000 : Nat) < 2 ^ (137 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 243446618006775326481245492220636025000000 = 137 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (243446618006775326481245492220636025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (973786472027101305924981968882544100000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1240330960907408129403077882677936712844441 : Int) * 1 * (973786472027101305924981968882544100000000 : Int) = (1240330960907408129403077882677936712844441 : Int) * 243446618006775326481245492220636025000000 * (4 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G002082F00LogArgument / pow2z (2 : Int)) = N3.frac (1240330960907408129403077882677936712844441) (973786472027101305924981968882544100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (973786472027101305924981968882544100000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (1240330960907408129403077882677936712844441 : Int) * 3 ≤ (4 : Int) * 973786472027101305924981968882544100000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G002082F00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (973786472027101305924981968882544100000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 973786472027101305924981968882544100000000 ≤ (1240330960907408129403077882677936712844441 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G002082F00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (139 : Int) - 137 = 2 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G002082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G002082F00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1240330960907408129403077882677936712844441 : Int) - (Nat.log2 243446618006775326481245492220636025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G002082F00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS005G002082F00LogDown_exact : rdn (q11EdgeS005G002082F00LogArgument / pow2z q11EdgeS005G002082F00LogK) = q11EdgeS005G002082F00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G002082F00LogK = pow2z (2 : Int) := by simp only [q11EdgeS005G002082F00LogK]
  have hBridge8 : pow2z q11EdgeS005G002082F00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082F00LogArgument = N3.frac (1240330960907408129403077882677936712844441) (243446618006775326481245492220636025000000) := by simp only [q11EdgeS005G002082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (243446618006775326481245492220636025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (973786472027101305924981968882544100000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1240330960907408129403077882677936712844441 : Int) * 1 * (973786472027101305924981968882544100000000 : Int) = (1240330960907408129403077882677936712844441 : Int) * 243446618006775326481245492220636025000000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G002082F00LogArgument / pow2z q11EdgeS005G002082F00LogK) = N3.frac (1240330960907408129403077882677936712844441) (973786472027101305924981968882544100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (973786472027101305924981968882544100000000 : Nat) := by decide +kernel
  have hInt17 : (1400469561842 : Int) * 973786472027101305924981968882544100000000 ≤ (1240330960907408129403077882677936712844441 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (1240330960907408129403077882677936712844441 : Int) * 1099511627776 < ((1400469561842 : Int)+1) * 973786472027101305924981968882544100000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G002082F00LogArgument / pow2z q11EdgeS005G002082F00LogK)) = N3.frac (1400469561842) 1099511627776 := root129_rdn_cert (1400469561842 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G002082F00LogDown = N3.frac (700234780921) (549755813888) := by simp only [q11EdgeS005G002082F00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1400469561842 : Int) * 549755813888 = (700234780921 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G002082F00LogArgument / pow2z q11EdgeS005G002082F00LogK)) = q11EdgeS005G002082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G002082F00LogUp_exact : rup (q11EdgeS005G002082F00LogArgument / pow2z q11EdgeS005G002082F00LogK) = q11EdgeS005G002082F00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G002082F00LogK = pow2z (2 : Int) := by simp only [q11EdgeS005G002082F00LogK]
  have hBridge8 : pow2z q11EdgeS005G002082F00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082F00LogArgument = N3.frac (1240330960907408129403077882677936712844441) (243446618006775326481245492220636025000000) := by simp only [q11EdgeS005G002082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (243446618006775326481245492220636025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (973786472027101305924981968882544100000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1240330960907408129403077882677936712844441 : Int) * 1 * (973786472027101305924981968882544100000000 : Int) = (1240330960907408129403077882677936712844441 : Int) * 243446618006775326481245492220636025000000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G002082F00LogArgument / pow2z q11EdgeS005G002082F00LogK) = N3.frac (1240330960907408129403077882677936712844441) (973786472027101305924981968882544100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (973786472027101305924981968882544100000000 : Nat) := by decide +kernel
  have hInt17 : ((1400469561843 : Int)-1) * 973786472027101305924981968882544100000000 < (1240330960907408129403077882677936712844441 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (1240330960907408129403077882677936712844441 : Int) * 1099511627776 ≤ (1400469561843 : Int) * 973786472027101305924981968882544100000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G002082F00LogArgument / pow2z q11EdgeS005G002082F00LogK)) = N3.frac (1400469561843) 1099511627776 := root129_rup_cert (1400469561843 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G002082F00LogUp = N3.frac (1400469561843) (1099511627776) := by simp only [q11EdgeS005G002082F00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1400469561843 : Int) * 1099511627776 = (1400469561843 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G002082F00LogArgument / pow2z q11EdgeS005G002082F00LogK)) = q11EdgeS005G002082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G002082F00LogY_exact : logCoordinate q11EdgeS005G002082F00LogDown = q11EdgeS005G002082F00LogY := by
  have hBridge1 : q11EdgeS005G002082F00LogDown = N3.frac (700234780921) (549755813888) := by simp only [q11EdgeS005G002082F00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((700234780921 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (150478967033 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G002082F00LogDown - (1 : Rat)) = N3.frac (150478967033) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((700234780921 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1249990594809 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G002082F00LogDown + (1 : Rat)) = N3.frac (1249990594809) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1249990594809 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1249990594809 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (150478967033 : Int) * 549755813888 * (1249990594809 : Int) = (150478967033 : Int) * 549755813888 * (1249990594809 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G002082F00LogDown - (1 : Rat)) / (q11EdgeS005G002082F00LogDown + (1 : Rat))) = N3.frac (150478967033) (1249990594809) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G002082F00LogDown = ((q11EdgeS005G002082F00LogDown - (1 : Rat)) / (q11EdgeS005G002082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G002082F00LogDown = N3.frac (150478967033) (1249990594809) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G002082F00LogY = N3.frac (150478967033) (1249990594809) := by simp only [q11EdgeS005G002082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1249990594809 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1249990594809 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (150478967033 : Int) * 1249990594809 = (150478967033 : Int) * 1249990594809 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G002082F00LogDown = q11EdgeS005G002082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G002082F00LogH0 : Rat := ((1200931400820228470148749671242134052241453149120066638520123883407874372291062271396220190040462871064953509168449513553604 : Rat) / 1195107378663241820716567156836347463972503038860632337891153503220119963547333131706006332217447907764865584882050113404795)
def q11EdgeS005G002082F00LogH1 : Rat := ((257200267472151824831807231695130366145932144223429312830407901125924686138375007307202650159587481 : Rat) / 764880232452658042630913263982220994117383542281288826751390574551014699062595818944078972717561195)
def q11EdgeS005G002082F00LogH2 : Rat := ((98931193692914124480304730472362700835647726737393369846751864769125760544 : Rat) / 489530715349792576201480835696943999287091023102258725019805693299346005595)
def q11EdgeS005G002082F00LogH3 : Rat := ((9053650116368638832453984962740431416058197079965 : Rat) / 62660874501214695002146402679292017013952222339599)
def q11EdgeS005G002082F00LogH4 : Rat := ((644112467922014892689596 : Rat) / 5729080452740177931737097)
def q11EdgeS005G002082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G002082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G002082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G002082F00LogP1 : Rat := ((22643919519318700823089 : Rat) / 1562476487110957617746481)
def q11EdgeS005G002082F00LogP2 : Rat := ((512747091197382462938434316163019606075501921 : Rat) / 2441332772774598506577132571920468195348787883361)
def q11EdgeS005G002082F00LogP3 : Rat := ((11610603866838294754241003244564029898086866141413803006301500653969 : Rat) / 3814525054673708385985564953482680513925384595602016039115369038696202641)
def q11EdgeS005G002082F00LogP4 : Rat := ((262909579531376848411154852089967565962104444870583317176100575145653894833026792074690241 : Rat) / 5960105707423309423098025433627696058057534095698354494166679801696218434253993394369446540656321)
def q11EdgeS005G002082F00LogP5 : Rat := ((5953303359766416590076686201061648344216325568673097591482512101115373701686314815254437136914107120771415774449 : Rat) / 9312525028544741460129094728594915303681841861251680554996001323793142573096102324981867523772321359206744817262728156401)
def q11EdgeS005G002082F00LogP6 : Rat := ((134806122152640362585578962429095322065822001175868346433370056109576812316968899653998081314836589746986686517195578705971734675452961 : Rat) / 14550601392733457951317562984155333723110122759567696726319418553504268426092241239168621394318664813470676828370992081642003900375156833335374881)
theorem q11EdgeS005G002082F00LogH6_exact : hsum (q11EdgeS005G002082F00LogY ^ 2) 6 0 = q11EdgeS005G002082F00LogH6 := by
  have hBridge1 : q11EdgeS005G002082F00LogY = N3.frac (150478967033) (1249990594809) := by simp only [q11EdgeS005G002082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1249990594809 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1249990594809 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1562476487110957617746481 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (150478967033 : Int) * (150478967033 : Int) * (1562476487110957617746481 : Int) = (22643919519318700823089 : Int) * 1249990594809 * 1249990594809 := by decide +kernel
  have hBridge6 : (q11EdgeS005G002082F00LogY * q11EdgeS005G002082F00LogY) = N3.frac (22643919519318700823089) (1562476487110957617746481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082F00LogY ^ 2) = (q11EdgeS005G002082F00LogY * q11EdgeS005G002082F00LogY) := pow_two q11EdgeS005G002082F00LogY
  have hBridge8 : (q11EdgeS005G002082F00LogY ^ 2) = N3.frac (22643919519318700823089) (1562476487110957617746481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082F00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G002082F00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G002082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G002082F00LogH5_exact : hsum (q11EdgeS005G002082F00LogY ^ 2) 5 1 = q11EdgeS005G002082F00LogH5 := by
  have hBridge1 : q11EdgeS005G002082F00LogY = N3.frac (150478967033) (1249990594809) := by simp only [q11EdgeS005G002082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1249990594809 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1249990594809 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1562476487110957617746481 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (150478967033 : Int) * (150478967033 : Int) * (1562476487110957617746481 : Int) = (22643919519318700823089 : Int) * 1249990594809 * 1249990594809 := by decide +kernel
  have hBridge6 : (q11EdgeS005G002082F00LogY * q11EdgeS005G002082F00LogY) = N3.frac (22643919519318700823089) (1562476487110957617746481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082F00LogY ^ 2) = (q11EdgeS005G002082F00LogY * q11EdgeS005G002082F00LogY) := pow_two q11EdgeS005G002082F00LogY
  have hBridge8 : (q11EdgeS005G002082F00LogY ^ 2) = N3.frac (22643919519318700823089) (1562476487110957617746481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082F00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G002082F00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G002082F00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G002082F00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1562476487110957617746481 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (22643919519318700823089 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1562476487110957617746481 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G002082F00LogY ^ 2) * q11EdgeS005G002082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G002082F00LogY ^ 2) * q11EdgeS005G002082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G002082F00LogY ^ 2) * q11EdgeS005G002082F00LogH6)) = q11EdgeS005G002082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G002082F00LogY ^ 2) 5 0 q11EdgeS005G002082F00LogH6 q11EdgeS005G002082F00LogH5 q11EdgeS005G002082F00LogH6_exact hBridge32
theorem q11EdgeS005G002082F00LogH4_exact : hsum (q11EdgeS005G002082F00LogY ^ 2) 4 2 = q11EdgeS005G002082F00LogH4 := by
  have hBridge1 : q11EdgeS005G002082F00LogY = N3.frac (150478967033) (1249990594809) := by simp only [q11EdgeS005G002082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1249990594809 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1249990594809 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1562476487110957617746481 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (150478967033 : Int) * (150478967033 : Int) * (1562476487110957617746481 : Int) = (22643919519318700823089 : Int) * 1249990594809 * 1249990594809 := by decide +kernel
  have hBridge6 : (q11EdgeS005G002082F00LogY * q11EdgeS005G002082F00LogY) = N3.frac (22643919519318700823089) (1562476487110957617746481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082F00LogY ^ 2) = (q11EdgeS005G002082F00LogY * q11EdgeS005G002082F00LogY) := pow_two q11EdgeS005G002082F00LogY
  have hBridge8 : (q11EdgeS005G002082F00LogY ^ 2) = N3.frac (22643919519318700823089) (1562476487110957617746481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082F00LogH4 = N3.frac (644112467922014892689596) (5729080452740177931737097) := by simp only [q11EdgeS005G002082F00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G002082F00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G002082F00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1562476487110957617746481 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (17187241358220533795211291 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (22643919519318700823089 : Int) * (1 : Int) * (17187241358220533795211291 : Int) = (22643919519318700823089 : Int) * 1562476487110957617746481 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G002082F00LogY ^ 2) * q11EdgeS005G002082F00LogH5) = N3.frac (22643919519318700823089) (17187241358220533795211291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (17187241358220533795211291 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (5729080452740177931737097 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 17187241358220533795211291 + (22643919519318700823089 : Int) * 9) * (5729080452740177931737097 : Int) = (644112467922014892689596 : Int) * 9 * 17187241358220533795211291 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G002082F00LogY ^ 2) * q11EdgeS005G002082F00LogH5)) = N3.frac (644112467922014892689596) (5729080452740177931737097) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5729080452740177931737097 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (5729080452740177931737097 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (644112467922014892689596 : Int) * 5729080452740177931737097 = (644112467922014892689596 : Int) * 5729080452740177931737097 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G002082F00LogY ^ 2) * q11EdgeS005G002082F00LogH5)) = q11EdgeS005G002082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G002082F00LogY ^ 2) 4 1 q11EdgeS005G002082F00LogH5 q11EdgeS005G002082F00LogH4 q11EdgeS005G002082F00LogH5_exact hBridge32
theorem q11EdgeS005G002082F00LogH3_exact : hsum (q11EdgeS005G002082F00LogY ^ 2) 3 3 = q11EdgeS005G002082F00LogH3 := by
  have hBridge1 : q11EdgeS005G002082F00LogY = N3.frac (150478967033) (1249990594809) := by simp only [q11EdgeS005G002082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1249990594809 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1249990594809 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1562476487110957617746481 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (150478967033 : Int) * (150478967033 : Int) * (1562476487110957617746481 : Int) = (22643919519318700823089 : Int) * 1249990594809 * 1249990594809 := by decide +kernel
  have hBridge6 : (q11EdgeS005G002082F00LogY * q11EdgeS005G002082F00LogY) = N3.frac (22643919519318700823089) (1562476487110957617746481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082F00LogY ^ 2) = (q11EdgeS005G002082F00LogY * q11EdgeS005G002082F00LogY) := pow_two q11EdgeS005G002082F00LogY
  have hBridge8 : (q11EdgeS005G002082F00LogY ^ 2) = N3.frac (22643919519318700823089) (1562476487110957617746481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082F00LogH3 = N3.frac (9053650116368638832453984962740431416058197079965) (62660874501214695002146402679292017013952222339599) := by simp only [q11EdgeS005G002082F00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G002082F00LogH4 = N3.frac (644112467922014892689596) (5729080452740177931737097) := by simp only [q11EdgeS005G002082F00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1562476487110957617746481 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (5729080452740177931737097 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (8951553500173527857449486097041716716278888905657 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (22643919519318700823089 : Int) * (644112467922014892689596 : Int) * (8951553500173527857449486097041716716278888905657 : Int) = (14585230885015853572071266528387814254186882044 : Int) * 1562476487110957617746481 * 5729080452740177931737097 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G002082F00LogY ^ 2) * q11EdgeS005G002082F00LogH4) = N3.frac (14585230885015853572071266528387814254186882044) (8951553500173527857449486097041716716278888905657) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (8951553500173527857449486097041716716278888905657 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (62660874501214695002146402679292017013952222339599 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 8951553500173527857449486097041716716278888905657 + (14585230885015853572071266528387814254186882044 : Int) * 7) * (62660874501214695002146402679292017013952222339599 : Int) = (9053650116368638832453984962740431416058197079965 : Int) * 7 * 8951553500173527857449486097041716716278888905657 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G002082F00LogY ^ 2) * q11EdgeS005G002082F00LogH4)) = N3.frac (9053650116368638832453984962740431416058197079965) (62660874501214695002146402679292017013952222339599) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (62660874501214695002146402679292017013952222339599 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (62660874501214695002146402679292017013952222339599 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (9053650116368638832453984962740431416058197079965 : Int) * 62660874501214695002146402679292017013952222339599 = (9053650116368638832453984962740431416058197079965 : Int) * 62660874501214695002146402679292017013952222339599 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G002082F00LogY ^ 2) * q11EdgeS005G002082F00LogH4)) = q11EdgeS005G002082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G002082F00LogY ^ 2) 3 2 q11EdgeS005G002082F00LogH4 q11EdgeS005G002082F00LogH3 q11EdgeS005G002082F00LogH4_exact hBridge32
theorem q11EdgeS005G002082F00LogH2_exact : hsum (q11EdgeS005G002082F00LogY ^ 2) 2 4 = q11EdgeS005G002082F00LogH2 := by
  have hBridge1 : q11EdgeS005G002082F00LogY = N3.frac (150478967033) (1249990594809) := by simp only [q11EdgeS005G002082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1249990594809 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1249990594809 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1562476487110957617746481 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (150478967033 : Int) * (150478967033 : Int) * (1562476487110957617746481 : Int) = (22643919519318700823089 : Int) * 1249990594809 * 1249990594809 := by decide +kernel
  have hBridge6 : (q11EdgeS005G002082F00LogY * q11EdgeS005G002082F00LogY) = N3.frac (22643919519318700823089) (1562476487110957617746481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082F00LogY ^ 2) = (q11EdgeS005G002082F00LogY * q11EdgeS005G002082F00LogY) := pow_two q11EdgeS005G002082F00LogY
  have hBridge8 : (q11EdgeS005G002082F00LogY ^ 2) = N3.frac (22643919519318700823089) (1562476487110957617746481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082F00LogH2 = N3.frac (98931193692914124480304730472362700835647726737393369846751864769125760544) (489530715349792576201480835696943999287091023102258725019805693299346005595) := by simp only [q11EdgeS005G002082F00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G002082F00LogH3 = N3.frac (9053650116368638832453984962740431416058197079965) (62660874501214695002146402679292017013952222339599) := by simp only [q11EdgeS005G002082F00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1562476487110957617746481 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (62660874501214695002146402679292017013952222339599 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (97906143069958515240296167139388799857418204620451745003961138659869201119 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (22643919519318700823089 : Int) * (9053650116368638832453984962740431416058197079965 : Int) * (97906143069958515240296167139388799857418204620451745003961138659869201119 : Int) = (205010124591121848001712666594780195645904423388324968558145221851311885 : Int) * 1562476487110957617746481 * 62660874501214695002146402679292017013952222339599 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G002082F00LogY ^ 2) * q11EdgeS005G002082F00LogH3) = N3.frac (205010124591121848001712666594780195645904423388324968558145221851311885) (97906143069958515240296167139388799857418204620451745003961138659869201119) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (97906143069958515240296167139388799857418204620451745003961138659869201119 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (489530715349792576201480835696943999287091023102258725019805693299346005595 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 97906143069958515240296167139388799857418204620451745003961138659869201119 + (205010124591121848001712666594780195645904423388324968558145221851311885 : Int) * 5) * (489530715349792576201480835696943999287091023102258725019805693299346005595 : Int) = (98931193692914124480304730472362700835647726737393369846751864769125760544 : Int) * 5 * 97906143069958515240296167139388799857418204620451745003961138659869201119 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G002082F00LogY ^ 2) * q11EdgeS005G002082F00LogH3)) = N3.frac (98931193692914124480304730472362700835647726737393369846751864769125760544) (489530715349792576201480835696943999287091023102258725019805693299346005595) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (489530715349792576201480835696943999287091023102258725019805693299346005595 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (489530715349792576201480835696943999287091023102258725019805693299346005595 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (98931193692914124480304730472362700835647726737393369846751864769125760544 : Int) * 489530715349792576201480835696943999287091023102258725019805693299346005595 = (98931193692914124480304730472362700835647726737393369846751864769125760544 : Int) * 489530715349792576201480835696943999287091023102258725019805693299346005595 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G002082F00LogY ^ 2) * q11EdgeS005G002082F00LogH3)) = q11EdgeS005G002082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G002082F00LogY ^ 2) 2 3 q11EdgeS005G002082F00LogH3 q11EdgeS005G002082F00LogH2 q11EdgeS005G002082F00LogH3_exact hBridge32
theorem q11EdgeS005G002082F00LogH1_exact : hsum (q11EdgeS005G002082F00LogY ^ 2) 1 5 = q11EdgeS005G002082F00LogH1 := by
  have hBridge1 : q11EdgeS005G002082F00LogY = N3.frac (150478967033) (1249990594809) := by simp only [q11EdgeS005G002082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1249990594809 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1249990594809 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1562476487110957617746481 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (150478967033 : Int) * (150478967033 : Int) * (1562476487110957617746481 : Int) = (22643919519318700823089 : Int) * 1249990594809 * 1249990594809 := by decide +kernel
  have hBridge6 : (q11EdgeS005G002082F00LogY * q11EdgeS005G002082F00LogY) = N3.frac (22643919519318700823089) (1562476487110957617746481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082F00LogY ^ 2) = (q11EdgeS005G002082F00LogY * q11EdgeS005G002082F00LogY) := pow_two q11EdgeS005G002082F00LogY
  have hBridge8 : (q11EdgeS005G002082F00LogY ^ 2) = N3.frac (22643919519318700823089) (1562476487110957617746481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082F00LogH1 = N3.frac (257200267472151824831807231695130366145932144223429312830407901125924686138375007307202650159587481) (764880232452658042630913263982220994117383542281288826751390574551014699062595818944078972717561195) := by simp only [q11EdgeS005G002082F00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G002082F00LogH2 = N3.frac (98931193692914124480304730472362700835647726737393369846751864769125760544) (489530715349792576201480835696943999287091023102258725019805693299346005595) := by simp only [q11EdgeS005G002082F00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1562476487110957617746481 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (489530715349792576201480835696943999287091023102258725019805693299346005595 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (764880232452658042630913263982220994117383542281288826751390574551014699062595818944078972717561195 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (22643919519318700823089 : Int) * (98931193692914124480304730472362700835647726737393369846751864769125760544 : Int) * (764880232452658042630913263982220994117383542281288826751390574551014699062595818944078972717561195 : Int) = (2240189987932477288169477034390034773470963462999703913277709608919786450843067659176325920400416 : Int) * 1562476487110957617746481 * 489530715349792576201480835696943999287091023102258725019805693299346005595 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G002082F00LogY ^ 2) * q11EdgeS005G002082F00LogH2) = N3.frac (2240189987932477288169477034390034773470963462999703913277709608919786450843067659176325920400416) (764880232452658042630913263982220994117383542281288826751390574551014699062595818944078972717561195) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (764880232452658042630913263982220994117383542281288826751390574551014699062595818944078972717561195 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (764880232452658042630913263982220994117383542281288826751390574551014699062595818944078972717561195 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 764880232452658042630913263982220994117383542281288826751390574551014699062595818944078972717561195 + (2240189987932477288169477034390034773470963462999703913277709608919786450843067659176325920400416 : Int) * 3) * (764880232452658042630913263982220994117383542281288826751390574551014699062595818944078972717561195 : Int) = (257200267472151824831807231695130366145932144223429312830407901125924686138375007307202650159587481 : Int) * 3 * 764880232452658042630913263982220994117383542281288826751390574551014699062595818944078972717561195 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G002082F00LogY ^ 2) * q11EdgeS005G002082F00LogH2)) = N3.frac (257200267472151824831807231695130366145932144223429312830407901125924686138375007307202650159587481) (764880232452658042630913263982220994117383542281288826751390574551014699062595818944078972717561195) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (764880232452658042630913263982220994117383542281288826751390574551014699062595818944078972717561195 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (764880232452658042630913263982220994117383542281288826751390574551014699062595818944078972717561195 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (257200267472151824831807231695130366145932144223429312830407901125924686138375007307202650159587481 : Int) * 764880232452658042630913263982220994117383542281288826751390574551014699062595818944078972717561195 = (257200267472151824831807231695130366145932144223429312830407901125924686138375007307202650159587481 : Int) * 764880232452658042630913263982220994117383542281288826751390574551014699062595818944078972717561195 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G002082F00LogY ^ 2) * q11EdgeS005G002082F00LogH2)) = q11EdgeS005G002082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G002082F00LogY ^ 2) 1 4 q11EdgeS005G002082F00LogH2 q11EdgeS005G002082F00LogH1 q11EdgeS005G002082F00LogH2_exact hBridge32
theorem q11EdgeS005G002082F00LogH0_exact : hsum (q11EdgeS005G002082F00LogY ^ 2) 0 6 = q11EdgeS005G002082F00LogH0 := by
  have hBridge1 : q11EdgeS005G002082F00LogY = N3.frac (150478967033) (1249990594809) := by simp only [q11EdgeS005G002082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1249990594809 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1249990594809 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1562476487110957617746481 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (150478967033 : Int) * (150478967033 : Int) * (1562476487110957617746481 : Int) = (22643919519318700823089 : Int) * 1249990594809 * 1249990594809 := by decide +kernel
  have hBridge6 : (q11EdgeS005G002082F00LogY * q11EdgeS005G002082F00LogY) = N3.frac (22643919519318700823089) (1562476487110957617746481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082F00LogY ^ 2) = (q11EdgeS005G002082F00LogY * q11EdgeS005G002082F00LogY) := pow_two q11EdgeS005G002082F00LogY
  have hBridge8 : (q11EdgeS005G002082F00LogY ^ 2) = N3.frac (22643919519318700823089) (1562476487110957617746481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082F00LogH0 = N3.frac (1200931400820228470148749671242134052241453149120066638520123883407874372291062271396220190040462871064953509168449513553604) (1195107378663241820716567156836347463972503038860632337891153503220119963547333131706006332217447907764865584882050113404795) := by simp only [q11EdgeS005G002082F00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G002082F00LogH1 = N3.frac (257200267472151824831807231695130366145932144223429312830407901125924686138375007307202650159587481) (764880232452658042630913263982220994117383542281288826751390574551014699062595818944078972717561195) := by simp only [q11EdgeS005G002082F00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1562476487110957617746481 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (764880232452658042630913263982220994117383542281288826751390574551014699062595818944078972717561195 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1195107378663241820716567156836347463972503038860632337891153503220119963547333131706006332217447907764865584882050113404795 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (22643919519318700823089 : Int) * (257200267472151824831807231695130366145932144223429312830407901125924686138375007307202650159587481 : Int) * (1195107378663241820716567156836347463972503038860632337891153503220119963547333131706006332217447907764865584882050113404795 : Int) = (5824022156986649432182514405786588268950110259434300628970380187754408743729139690213857823014963300087924286399400148809 : Int) * 1562476487110957617746481 * 764880232452658042630913263982220994117383542281288826751390574551014699062595818944078972717561195 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G002082F00LogY ^ 2) * q11EdgeS005G002082F00LogH1) = N3.frac (5824022156986649432182514405786588268950110259434300628970380187754408743729139690213857823014963300087924286399400148809) (1195107378663241820716567156836347463972503038860632337891153503220119963547333131706006332217447907764865584882050113404795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1195107378663241820716567156836347463972503038860632337891153503220119963547333131706006332217447907764865584882050113404795 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1195107378663241820716567156836347463972503038860632337891153503220119963547333131706006332217447907764865584882050113404795 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1195107378663241820716567156836347463972503038860632337891153503220119963547333131706006332217447907764865584882050113404795 + (5824022156986649432182514405786588268950110259434300628970380187754408743729139690213857823014963300087924286399400148809 : Int) * 1) * (1195107378663241820716567156836347463972503038860632337891153503220119963547333131706006332217447907764865584882050113404795 : Int) = (1200931400820228470148749671242134052241453149120066638520123883407874372291062271396220190040462871064953509168449513553604 : Int) * 1 * 1195107378663241820716567156836347463972503038860632337891153503220119963547333131706006332217447907764865584882050113404795 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G002082F00LogY ^ 2) * q11EdgeS005G002082F00LogH1)) = N3.frac (1200931400820228470148749671242134052241453149120066638520123883407874372291062271396220190040462871064953509168449513553604) (1195107378663241820716567156836347463972503038860632337891153503220119963547333131706006332217447907764865584882050113404795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1195107378663241820716567156836347463972503038860632337891153503220119963547333131706006332217447907764865584882050113404795 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1195107378663241820716567156836347463972503038860632337891153503220119963547333131706006332217447907764865584882050113404795 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1200931400820228470148749671242134052241453149120066638520123883407874372291062271396220190040462871064953509168449513553604 : Int) * 1195107378663241820716567156836347463972503038860632337891153503220119963547333131706006332217447907764865584882050113404795 = (1200931400820228470148749671242134052241453149120066638520123883407874372291062271396220190040462871064953509168449513553604 : Int) * 1195107378663241820716567156836347463972503038860632337891153503220119963547333131706006332217447907764865584882050113404795 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G002082F00LogY ^ 2) * q11EdgeS005G002082F00LogH1)) = q11EdgeS005G002082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G002082F00LogY ^ 2) 0 5 q11EdgeS005G002082F00LogH1 q11EdgeS005G002082F00LogH0 q11EdgeS005G002082F00LogH1_exact hBridge32
theorem q11EdgeS005G002082F00LogP0_exact : (q11EdgeS005G002082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G002082F00LogP0 := by
  have hBridge1 : q11EdgeS005G002082F00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G002082F00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G002082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G002082F00LogP1_exact : (q11EdgeS005G002082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G002082F00LogP1 := by
  have hBridge1 : q11EdgeS005G002082F00LogP1 = N3.frac (22643919519318700823089) (1562476487110957617746481) := by simp only [q11EdgeS005G002082F00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G002082F00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G002082F00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G002082F00LogY = N3.frac (150478967033) (1249990594809) := by simp only [q11EdgeS005G002082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1249990594809 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1249990594809 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1562476487110957617746481 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (150478967033 : Int) * (150478967033 : Int) * (1562476487110957617746481 : Int) = (22643919519318700823089 : Int) * 1249990594809 * 1249990594809 := by decide +kernel
  have hBridge8 : (q11EdgeS005G002082F00LogY * q11EdgeS005G002082F00LogY) = N3.frac (22643919519318700823089) (1562476487110957617746481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082F00LogY ^ 2) = (q11EdgeS005G002082F00LogY * q11EdgeS005G002082F00LogY) := pow_two q11EdgeS005G002082F00LogY
  have hBridge10 : (q11EdgeS005G002082F00LogY ^ 2) = N3.frac (22643919519318700823089) (1562476487110957617746481) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1562476487110957617746481 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1562476487110957617746481 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (22643919519318700823089 : Int) * (1562476487110957617746481 : Int) = (22643919519318700823089 : Int) * 1 * 1562476487110957617746481 := by decide +kernel
  have hBridge15 : (q11EdgeS005G002082F00LogP0 * (q11EdgeS005G002082F00LogY ^ 2)) = N3.frac (22643919519318700823089) (1562476487110957617746481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1562476487110957617746481 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1562476487110957617746481 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (22643919519318700823089 : Int) * 1562476487110957617746481 = (22643919519318700823089 : Int) * 1562476487110957617746481 := by decide +kernel
  have hBridge19 : (q11EdgeS005G002082F00LogP0 * (q11EdgeS005G002082F00LogY ^ 2)) = q11EdgeS005G002082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082F00LogY ^ 2) 0 q11EdgeS005G002082F00LogP0 q11EdgeS005G002082F00LogP1 q11EdgeS005G002082F00LogP0_exact hBridge19
theorem q11EdgeS005G002082F00LogP2_exact : (q11EdgeS005G002082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G002082F00LogP2 := by
  have hBridge1 : q11EdgeS005G002082F00LogP2 = N3.frac (512747091197382462938434316163019606075501921) (2441332772774598506577132571920468195348787883361) := by simp only [q11EdgeS005G002082F00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G002082F00LogP1 = N3.frac (22643919519318700823089) (1562476487110957617746481) := by simp only [q11EdgeS005G002082F00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G002082F00LogY = N3.frac (150478967033) (1249990594809) := by simp only [q11EdgeS005G002082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1249990594809 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1249990594809 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1562476487110957617746481 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (150478967033 : Int) * (150478967033 : Int) * (1562476487110957617746481 : Int) = (22643919519318700823089 : Int) * 1249990594809 * 1249990594809 := by decide +kernel
  have hBridge8 : (q11EdgeS005G002082F00LogY * q11EdgeS005G002082F00LogY) = N3.frac (22643919519318700823089) (1562476487110957617746481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082F00LogY ^ 2) = (q11EdgeS005G002082F00LogY * q11EdgeS005G002082F00LogY) := pow_two q11EdgeS005G002082F00LogY
  have hBridge10 : (q11EdgeS005G002082F00LogY ^ 2) = N3.frac (22643919519318700823089) (1562476487110957617746481) := hBridge9.trans hBridge8
  have hInt11 : (1562476487110957617746481 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1562476487110957617746481 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2441332772774598506577132571920468195348787883361 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (22643919519318700823089 : Int) * (22643919519318700823089 : Int) * (2441332772774598506577132571920468195348787883361 : Int) = (512747091197382462938434316163019606075501921 : Int) * 1562476487110957617746481 * 1562476487110957617746481 := by decide +kernel
  have hBridge15 : (q11EdgeS005G002082F00LogP1 * (q11EdgeS005G002082F00LogY ^ 2)) = N3.frac (512747091197382462938434316163019606075501921) (2441332772774598506577132571920468195348787883361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2441332772774598506577132571920468195348787883361 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2441332772774598506577132571920468195348787883361 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (512747091197382462938434316163019606075501921 : Int) * 2441332772774598506577132571920468195348787883361 = (512747091197382462938434316163019606075501921 : Int) * 2441332772774598506577132571920468195348787883361 := by decide +kernel
  have hBridge19 : (q11EdgeS005G002082F00LogP1 * (q11EdgeS005G002082F00LogY ^ 2)) = q11EdgeS005G002082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082F00LogY ^ 2) 1 q11EdgeS005G002082F00LogP1 q11EdgeS005G002082F00LogP2 q11EdgeS005G002082F00LogP1_exact hBridge19
theorem q11EdgeS005G002082F00LogP3_exact : (q11EdgeS005G002082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G002082F00LogP3 := by
  have hBridge1 : q11EdgeS005G002082F00LogP3 = N3.frac (11610603866838294754241003244564029898086866141413803006301500653969) (3814525054673708385985564953482680513925384595602016039115369038696202641) := by simp only [q11EdgeS005G002082F00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G002082F00LogP2 = N3.frac (512747091197382462938434316163019606075501921) (2441332772774598506577132571920468195348787883361) := by simp only [q11EdgeS005G002082F00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G002082F00LogY = N3.frac (150478967033) (1249990594809) := by simp only [q11EdgeS005G002082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1249990594809 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1249990594809 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1562476487110957617746481 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (150478967033 : Int) * (150478967033 : Int) * (1562476487110957617746481 : Int) = (22643919519318700823089 : Int) * 1249990594809 * 1249990594809 := by decide +kernel
  have hBridge8 : (q11EdgeS005G002082F00LogY * q11EdgeS005G002082F00LogY) = N3.frac (22643919519318700823089) (1562476487110957617746481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082F00LogY ^ 2) = (q11EdgeS005G002082F00LogY * q11EdgeS005G002082F00LogY) := pow_two q11EdgeS005G002082F00LogY
  have hBridge10 : (q11EdgeS005G002082F00LogY ^ 2) = N3.frac (22643919519318700823089) (1562476487110957617746481) := hBridge9.trans hBridge8
  have hInt11 : (2441332772774598506577132571920468195348787883361 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1562476487110957617746481 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3814525054673708385985564953482680513925384595602016039115369038696202641 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (512747091197382462938434316163019606075501921 : Int) * (22643919519318700823089 : Int) * (3814525054673708385985564953482680513925384595602016039115369038696202641 : Int) = (11610603866838294754241003244564029898086866141413803006301500653969 : Int) * 2441332772774598506577132571920468195348787883361 * 1562476487110957617746481 := by decide +kernel
  have hBridge15 : (q11EdgeS005G002082F00LogP2 * (q11EdgeS005G002082F00LogY ^ 2)) = N3.frac (11610603866838294754241003244564029898086866141413803006301500653969) (3814525054673708385985564953482680513925384595602016039115369038696202641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3814525054673708385985564953482680513925384595602016039115369038696202641 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3814525054673708385985564953482680513925384595602016039115369038696202641 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (11610603866838294754241003244564029898086866141413803006301500653969 : Int) * 3814525054673708385985564953482680513925384595602016039115369038696202641 = (11610603866838294754241003244564029898086866141413803006301500653969 : Int) * 3814525054673708385985564953482680513925384595602016039115369038696202641 := by decide +kernel
  have hBridge19 : (q11EdgeS005G002082F00LogP2 * (q11EdgeS005G002082F00LogY ^ 2)) = q11EdgeS005G002082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082F00LogY ^ 2) 2 q11EdgeS005G002082F00LogP2 q11EdgeS005G002082F00LogP3 q11EdgeS005G002082F00LogP2_exact hBridge19
theorem q11EdgeS005G002082F00LogP4_exact : (q11EdgeS005G002082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G002082F00LogP4 := by
  have hBridge1 : q11EdgeS005G002082F00LogP4 = N3.frac (262909579531376848411154852089967565962104444870583317176100575145653894833026792074690241) (5960105707423309423098025433627696058057534095698354494166679801696218434253993394369446540656321) := by simp only [q11EdgeS005G002082F00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G002082F00LogP3 = N3.frac (11610603866838294754241003244564029898086866141413803006301500653969) (3814525054673708385985564953482680513925384595602016039115369038696202641) := by simp only [q11EdgeS005G002082F00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G002082F00LogY = N3.frac (150478967033) (1249990594809) := by simp only [q11EdgeS005G002082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1249990594809 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1249990594809 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1562476487110957617746481 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (150478967033 : Int) * (150478967033 : Int) * (1562476487110957617746481 : Int) = (22643919519318700823089 : Int) * 1249990594809 * 1249990594809 := by decide +kernel
  have hBridge8 : (q11EdgeS005G002082F00LogY * q11EdgeS005G002082F00LogY) = N3.frac (22643919519318700823089) (1562476487110957617746481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082F00LogY ^ 2) = (q11EdgeS005G002082F00LogY * q11EdgeS005G002082F00LogY) := pow_two q11EdgeS005G002082F00LogY
  have hBridge10 : (q11EdgeS005G002082F00LogY ^ 2) = N3.frac (22643919519318700823089) (1562476487110957617746481) := hBridge9.trans hBridge8
  have hInt11 : (3814525054673708385985564953482680513925384595602016039115369038696202641 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1562476487110957617746481 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5960105707423309423098025433627696058057534095698354494166679801696218434253993394369446540656321 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11610603866838294754241003244564029898086866141413803006301500653969 : Int) * (22643919519318700823089 : Int) * (5960105707423309423098025433627696058057534095698354494166679801696218434253993394369446540656321 : Int) = (262909579531376848411154852089967565962104444870583317176100575145653894833026792074690241 : Int) * 3814525054673708385985564953482680513925384595602016039115369038696202641 * 1562476487110957617746481 := by decide +kernel
  have hBridge15 : (q11EdgeS005G002082F00LogP3 * (q11EdgeS005G002082F00LogY ^ 2)) = N3.frac (262909579531376848411154852089967565962104444870583317176100575145653894833026792074690241) (5960105707423309423098025433627696058057534095698354494166679801696218434253993394369446540656321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5960105707423309423098025433627696058057534095698354494166679801696218434253993394369446540656321 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5960105707423309423098025433627696058057534095698354494166679801696218434253993394369446540656321 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (262909579531376848411154852089967565962104444870583317176100575145653894833026792074690241 : Int) * 5960105707423309423098025433627696058057534095698354494166679801696218434253993394369446540656321 = (262909579531376848411154852089967565962104444870583317176100575145653894833026792074690241 : Int) * 5960105707423309423098025433627696058057534095698354494166679801696218434253993394369446540656321 := by decide +kernel
  have hBridge19 : (q11EdgeS005G002082F00LogP3 * (q11EdgeS005G002082F00LogY ^ 2)) = q11EdgeS005G002082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082F00LogY ^ 2) 3 q11EdgeS005G002082F00LogP3 q11EdgeS005G002082F00LogP4 q11EdgeS005G002082F00LogP3_exact hBridge19
theorem q11EdgeS005G002082F00LogP5_exact : (q11EdgeS005G002082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G002082F00LogP5 := by
  have hBridge1 : q11EdgeS005G002082F00LogP5 = N3.frac (5953303359766416590076686201061648344216325568673097591482512101115373701686314815254437136914107120771415774449) (9312525028544741460129094728594915303681841861251680554996001323793142573096102324981867523772321359206744817262728156401) := by simp only [q11EdgeS005G002082F00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G002082F00LogP4 = N3.frac (262909579531376848411154852089967565962104444870583317176100575145653894833026792074690241) (5960105707423309423098025433627696058057534095698354494166679801696218434253993394369446540656321) := by simp only [q11EdgeS005G002082F00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G002082F00LogY = N3.frac (150478967033) (1249990594809) := by simp only [q11EdgeS005G002082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1249990594809 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1249990594809 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1562476487110957617746481 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (150478967033 : Int) * (150478967033 : Int) * (1562476487110957617746481 : Int) = (22643919519318700823089 : Int) * 1249990594809 * 1249990594809 := by decide +kernel
  have hBridge8 : (q11EdgeS005G002082F00LogY * q11EdgeS005G002082F00LogY) = N3.frac (22643919519318700823089) (1562476487110957617746481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082F00LogY ^ 2) = (q11EdgeS005G002082F00LogY * q11EdgeS005G002082F00LogY) := pow_two q11EdgeS005G002082F00LogY
  have hBridge10 : (q11EdgeS005G002082F00LogY ^ 2) = N3.frac (22643919519318700823089) (1562476487110957617746481) := hBridge9.trans hBridge8
  have hInt11 : (5960105707423309423098025433627696058057534095698354494166679801696218434253993394369446540656321 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1562476487110957617746481 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (9312525028544741460129094728594915303681841861251680554996001323793142573096102324981867523772321359206744817262728156401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (262909579531376848411154852089967565962104444870583317176100575145653894833026792074690241 : Int) * (22643919519318700823089 : Int) * (9312525028544741460129094728594915303681841861251680554996001323793142573096102324981867523772321359206744817262728156401 : Int) = (5953303359766416590076686201061648344216325568673097591482512101115373701686314815254437136914107120771415774449 : Int) * 5960105707423309423098025433627696058057534095698354494166679801696218434253993394369446540656321 * 1562476487110957617746481 := by decide +kernel
  have hBridge15 : (q11EdgeS005G002082F00LogP4 * (q11EdgeS005G002082F00LogY ^ 2)) = N3.frac (5953303359766416590076686201061648344216325568673097591482512101115373701686314815254437136914107120771415774449) (9312525028544741460129094728594915303681841861251680554996001323793142573096102324981867523772321359206744817262728156401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9312525028544741460129094728594915303681841861251680554996001323793142573096102324981867523772321359206744817262728156401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (9312525028544741460129094728594915303681841861251680554996001323793142573096102324981867523772321359206744817262728156401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5953303359766416590076686201061648344216325568673097591482512101115373701686314815254437136914107120771415774449 : Int) * 9312525028544741460129094728594915303681841861251680554996001323793142573096102324981867523772321359206744817262728156401 = (5953303359766416590076686201061648344216325568673097591482512101115373701686314815254437136914107120771415774449 : Int) * 9312525028544741460129094728594915303681841861251680554996001323793142573096102324981867523772321359206744817262728156401 := by decide +kernel
  have hBridge19 : (q11EdgeS005G002082F00LogP4 * (q11EdgeS005G002082F00LogY ^ 2)) = q11EdgeS005G002082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082F00LogY ^ 2) 4 q11EdgeS005G002082F00LogP4 q11EdgeS005G002082F00LogP5 q11EdgeS005G002082F00LogP4_exact hBridge19
theorem q11EdgeS005G002082F00LogP6_exact : (q11EdgeS005G002082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G002082F00LogP6 := by
  have hBridge1 : q11EdgeS005G002082F00LogP6 = N3.frac (134806122152640362585578962429095322065822001175868346433370056109576812316968899653998081314836589746986686517195578705971734675452961) (14550601392733457951317562984155333723110122759567696726319418553504268426092241239168621394318664813470676828370992081642003900375156833335374881) := by simp only [q11EdgeS005G002082F00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G002082F00LogP5 = N3.frac (5953303359766416590076686201061648344216325568673097591482512101115373701686314815254437136914107120771415774449) (9312525028544741460129094728594915303681841861251680554996001323793142573096102324981867523772321359206744817262728156401) := by simp only [q11EdgeS005G002082F00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G002082F00LogY = N3.frac (150478967033) (1249990594809) := by simp only [q11EdgeS005G002082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1249990594809 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1249990594809 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1562476487110957617746481 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (150478967033 : Int) * (150478967033 : Int) * (1562476487110957617746481 : Int) = (22643919519318700823089 : Int) * 1249990594809 * 1249990594809 := by decide +kernel
  have hBridge8 : (q11EdgeS005G002082F00LogY * q11EdgeS005G002082F00LogY) = N3.frac (22643919519318700823089) (1562476487110957617746481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082F00LogY ^ 2) = (q11EdgeS005G002082F00LogY * q11EdgeS005G002082F00LogY) := pow_two q11EdgeS005G002082F00LogY
  have hBridge10 : (q11EdgeS005G002082F00LogY ^ 2) = N3.frac (22643919519318700823089) (1562476487110957617746481) := hBridge9.trans hBridge8
  have hInt11 : (9312525028544741460129094728594915303681841861251680554996001323793142573096102324981867523772321359206744817262728156401 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1562476487110957617746481 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (14550601392733457951317562984155333723110122759567696726319418553504268426092241239168621394318664813470676828370992081642003900375156833335374881 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5953303359766416590076686201061648344216325568673097591482512101115373701686314815254437136914107120771415774449 : Int) * (22643919519318700823089 : Int) * (14550601392733457951317562984155333723110122759567696726319418553504268426092241239168621394318664813470676828370992081642003900375156833335374881 : Int) = (134806122152640362585578962429095322065822001175868346433370056109576812316968899653998081314836589746986686517195578705971734675452961 : Int) * 9312525028544741460129094728594915303681841861251680554996001323793142573096102324981867523772321359206744817262728156401 * 1562476487110957617746481 := by decide +kernel
  have hBridge15 : (q11EdgeS005G002082F00LogP5 * (q11EdgeS005G002082F00LogY ^ 2)) = N3.frac (134806122152640362585578962429095322065822001175868346433370056109576812316968899653998081314836589746986686517195578705971734675452961) (14550601392733457951317562984155333723110122759567696726319418553504268426092241239168621394318664813470676828370992081642003900375156833335374881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14550601392733457951317562984155333723110122759567696726319418553504268426092241239168621394318664813470676828370992081642003900375156833335374881 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (14550601392733457951317562984155333723110122759567696726319418553504268426092241239168621394318664813470676828370992081642003900375156833335374881 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (134806122152640362585578962429095322065822001175868346433370056109576812316968899653998081314836589746986686517195578705971734675452961 : Int) * 14550601392733457951317562984155333723110122759567696726319418553504268426092241239168621394318664813470676828370992081642003900375156833335374881 = (134806122152640362585578962429095322065822001175868346433370056109576812316968899653998081314836589746986686517195578705971734675452961 : Int) * 14550601392733457951317562984155333723110122759567696726319418553504268426092241239168621394318664813470676828370992081642003900375156833335374881 := by decide +kernel
  have hBridge19 : (q11EdgeS005G002082F00LogP5 * (q11EdgeS005G002082F00LogY ^ 2)) = q11EdgeS005G002082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082F00LogY ^ 2) 5 q11EdgeS005G002082F00LogP5 q11EdgeS005G002082F00LogP6 q11EdgeS005G002082F00LogP5_exact hBridge19
def q11EdgeS005G002082F00LogPositive : QI := ⟨((1790264234829 : Rat) / 1099511627776), ((1790264234835 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G002082F00LogPositive_exact : logPos q11EdgeS005G002082F00LogArgument q11EdgeS005G002082F00LogK = q11EdgeS005G002082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G002082F00LogArgument q11EdgeS005G002082F00LogK q11EdgeS005G002082F00LogDown q11EdgeS005G002082F00LogUp q11EdgeS005G002082F00LogY q11EdgeS005G002082F00LogH0 q11EdgeS005G002082F00LogP6 q11EdgeS005G002082F00LogPositive
    q11EdgeS005G002082F00LogDown_exact q11EdgeS005G002082F00LogUp_exact q11EdgeS005G002082F00LogY_exact q11EdgeS005G002082F00LogH0_exact q11EdgeS005G002082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G002082F00LogDown = N3.frac (700234780921) (549755813888) := by simp only [q11EdgeS005G002082F00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G002082F00LogUp = N3.frac (1400469561843) (1099511627776) := by simp only [q11EdgeS005G002082F00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G002082F00LogY = N3.frac (150478967033) (1249990594809) := by simp only [q11EdgeS005G002082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G002082F00LogH0 = N3.frac (1200931400820228470148749671242134052241453149120066638520123883407874372291062271396220190040462871064953509168449513553604) (1195107378663241820716567156836347463972503038860632337891153503220119963547333131706006332217447907764865584882050113404795) := by simp only [q11EdgeS005G002082F00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G002082F00LogP6 = N3.frac (134806122152640362585578962429095322065822001175868346433370056109576812316968899653998081314836589746986686517195578705971734675452961) (14550601392733457951317562984155333723110122759567696726319418553504268426092241239168621394318664813470676828370992081642003900375156833335374881) := by simp only [q11EdgeS005G002082F00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (700234780921 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G002082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (1249990594809 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 1249990594809 ≤ (150478967033 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G002082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1249990594809 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1195107378663241820716567156836347463972503038860632337891153503220119963547333131706006332217447907764865584882050113404795 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1493872983115890438781705918974459957161987771565961857694423236189241850090866338926863592126408170154976902158647499362205606242709155 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (150478967033 : Int) * (1200931400820228470148749671242134052241453149120066638520123883407874372291062271396220190040462871064953509168449513553604 : Int) * (1493872983115890438781705918974459957161987771565961857694423236189241850090866338926863592126408170154976902158647499362205606242709155 : Int) = (180714916672921669119041726385014678207808328182452540656632849758409463360592328217981916857907807311043668707836777593757662994336932 : Int) * 1249990594809 * 1195107378663241820716567156836347463972503038860632337891153503220119963547333131706006332217447907764865584882050113404795 := by decide +kernel
  have hBridge21 : (q11EdgeS005G002082F00LogY * q11EdgeS005G002082F00LogH0) = N3.frac (180714916672921669119041726385014678207808328182452540656632849758409463360592328217981916857907807311043668707836777593757662994336932) (1493872983115890438781705918974459957161987771565961857694423236189241850090866338926863592126408170154976902158647499362205606242709155) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1493872983115890438781705918974459957161987771565961857694423236189241850090866338926863592126408170154976902158647499362205606242709155 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1493872983115890438781705918974459957161987771565961857694423236189241850090866338926863592126408170154976902158647499362205606242709155 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (180714916672921669119041726385014678207808328182452540656632849758409463360592328217981916857907807311043668707836777593757662994336932 : Int) * (1493872983115890438781705918974459957161987771565961857694423236189241850090866338926863592126408170154976902158647499362205606242709155 : Int) = (361429833345843338238083452770029356415616656364905081313265699516818926721184656435963833715815614622087337415673555187515325988673864 : Int) * 1 * 1493872983115890438781705918974459957161987771565961857694423236189241850090866338926863592126408170154976902158647499362205606242709155 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G002082F00LogY * q11EdgeS005G002082F00LogH0)) = N3.frac (361429833345843338238083452770029356415616656364905081313265699516818926721184656435963833715815614622087337415673555187515325988673864) (1493872983115890438781705918974459957161987771565961857694423236189241850090866338926863592126408170154976902158647499362205606242709155) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1249990594809 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (14550601392733457951317562984155333723110122759567696726319418553504268426092241239168621394318664813470676828370992081642003900375156833335374881 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (18188114889731558914962831119812646643000318857641033726634132083021830881251438882048304285332910763480910364375269998653117544828640268347546126882187592729 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (150478967033 : Int) * (134806122152640362585578962429095322065822001175868346433370056109576812316968899653998081314836589746986686517195578705971734675452961 : Int) * (18188114889731558914962831119812646643000318857641033726634132083021830881251438882048304285332910763480910364375269998653117544828640268347546126882187592729 : Int) = (20285486011253740115420503328586180569157346370989580138095315804402369376226391397520262384820548482318955411510979075709277462457309072661234713 : Int) * 1249990594809 * 14550601392733457951317562984155333723110122759567696726319418553504268426092241239168621394318664813470676828370992081642003900375156833335374881 := by decide +kernel
  have hBridge31 : (q11EdgeS005G002082F00LogY * q11EdgeS005G002082F00LogP6) = N3.frac (20285486011253740115420503328586180569157346370989580138095315804402369376226391397520262384820548482318955411510979075709277462457309072661234713) (18188114889731558914962831119812646643000318857641033726634132083021830881251438882048304285332910763480910364375269998653117544828640268347546126882187592729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1249990594809 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1249990594809 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1562476487110957617746481 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (150478967033 : Int) * (150478967033 : Int) * (1562476487110957617746481 : Int) = (22643919519318700823089 : Int) * 1249990594809 * 1249990594809 := by decide +kernel
  have hBridge36 : (q11EdgeS005G002082F00LogY * q11EdgeS005G002082F00LogY) = N3.frac (22643919519318700823089) (1562476487110957617746481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G002082F00LogY ^ 2) = (q11EdgeS005G002082F00LogY * q11EdgeS005G002082F00LogY) := pow_two q11EdgeS005G002082F00LogY
  have hBridge38 : (q11EdgeS005G002082F00LogY ^ 2) = N3.frac (22643919519318700823089) (1562476487110957617746481) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1562476487110957617746481 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1562476487110957617746481 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 1562476487110957617746481 - (22643919519318700823089 : Int) * 1) * (1562476487110957617746481 : Int) = (1539832567591638916923392 : Int) * 1 * 1562476487110957617746481 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G002082F00LogY ^ 2)) = N3.frac (1539832567591638916923392) (1562476487110957617746481) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (18188114889731558914962831119812646643000318857641033726634132083021830881251438882048304285332910763480910364375269998653117544828640268347546126882187592729 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1562476487110957617746481 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (17924526788938617869546436319904866269006264761979849876591864480866797793872455412086977633965180601294022560271275841389303529579318788226046141769950691328 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (1539832567591638916923392 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (20285486011253740115420503328586180569157346370989580138095315804402369376226391397520262384820548482318955411510979075709277462457309072661234713 : Int) * 1562476487110957617746481 * (17924526788938617869546436319904866269006264761979849876591864480866797793872455412086977633965180601294022560271275841389303529579318788226046141769950691328 : Int) = (20285486011253740115420503328586180569157346370989580138095315804402369376226391397520262384820548482318955411510979075709277462457309072661234713 : Int) * 18188114889731558914962831119812646643000318857641033726634132083021830881251438882048304285332910763480910364375269998653117544828640268347546126882187592729 * (1539832567591638916923392 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G002082F00LogY * q11EdgeS005G002082F00LogP6) / ((1 : Rat) - (q11EdgeS005G002082F00LogY ^ 2))) = N3.frac (20285486011253740115420503328586180569157346370989580138095315804402369376226391397520262384820548482318955411510979075709277462457309072661234713) (17924526788938617869546436319904866269006264761979849876591864480866797793872455412086977633965180601294022560271275841389303529579318788226046141769950691328) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (17924526788938617869546436319904866269006264761979849876591864480866797793872455412086977633965180601294022560271275841389303529579318788226046141769950691328 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (8962263394469308934773218159952433134503132380989924938295932240433398896936227706043488816982590300647011280135637920694651764789659394113023070884975345664 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (20285486011253740115420503328586180569157346370989580138095315804402369376226391397520262384820548482318955411510979075709277462457309072661234713 : Int) * (8962263394469308934773218159952433134503132380989924938295932240433398896936227706043488816982590300647011280135637920694651764789659394113023070884975345664 : Int) = (20285486011253740115420503328586180569157346370989580138095315804402369376226391397520262384820548482318955411510979075709277462457309072661234713 : Int) * 1 * 17924526788938617869546436319904866269006264761979849876591864480866797793872455412086977633965180601294022560271275841389303529579318788226046141769950691328 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G002082F00LogY * q11EdgeS005G002082F00LogP6) / ((1 : Rat) - (q11EdgeS005G002082F00LogY ^ 2)))) = N3.frac (20285486011253740115420503328586180569157346370989580138095315804402369376226391397520262384820548482318955411510979075709277462457309072661234713) (8962263394469308934773218159952433134503132380989924938295932240433398896936227706043488816982590300647011280135637920694651764789659394113023070884975345664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS005G002082F00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS005G002082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS005G002082F00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G002082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1400469561843 : Int) * 549755813888 - (700234780921 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge70 : (q11EdgeS005G002082F00LogUp - q11EdgeS005G002082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1400469561842 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (700234780921 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 549755813888 * (1400469561842 : Int) = (1 : Int) * 1099511627776 * (700234780921 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G002082F00LogUp - q11EdgeS005G002082F00LogDown) / q11EdgeS005G002082F00LogDown) = N3.frac (1) (1400469561842) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1493872983115890438781705918974459957161987771565961857694423236189241850090866338926863592126408170154976902158647499362205606242709155 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (8962263394469308934773218159952433134503132380989924938295932240433398896936227706043488816982590300647011280135637920694651764789659394113023070884975345664 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (3450471406870683939887688991581686756783705966681121101243933912566858575320447666826743194538297265749099342852220599467440929444018866733513882290715508080640 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((361429833345843338238083452770029356415616656364905081313265699516818926721184656435963833715815614622087337415673555187515325988673864 : Int) * 8962263394469308934773218159952433134503132380989924938295932240433398896936227706043488816982590300647011280135637920694651764789659394113023070884975345664 - (20285486011253740115420503328586180569157346370989580138095315804402369376226391397520262384820548482318955411510979075709277462457309072661234713 : Int) * 1493872983115890438781705918974459957161987771565961857694423236189241850090866338926863592126408170154976902158647499362205606242709155) * (3450471406870683939887688991581686756783705966681121101243933912566858575320447666826743194538297265749099342852220599467440929444018866733513882290715508080640 : Int) = (834812142419912240050968494035038476595826274775571489036002548964646436415402353564117111225434270930981686290864707918760830617236231079900945611762865575527 : Int) * 1493872983115890438781705918974459957161987771565961857694423236189241850090866338926863592126408170154976902158647499362205606242709155 * 8962263394469308934773218159952433134503132380989924938295932240433398896936227706043488816982590300647011280135637920694651764789659394113023070884975345664 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G002082F00LogY * q11EdgeS005G002082F00LogH0)) - ((2 : Rat) * ((q11EdgeS005G002082F00LogY * q11EdgeS005G002082F00LogP6) / ((1 : Rat) - (q11EdgeS005G002082F00LogY ^ 2))))) = N3.frac (834812142419912240050968494035038476595826274775571489036002548964646436415402353564117111225434270930981686290864707918760830617236231079900945611762865575527) (3450471406870683939887688991581686756783705966681121101243933912566858575320447666826743194538297265749099342852220599467440929444018866733513882290715508080640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G002082F00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (3450471406870683939887688991581686756783705966681121101243933912566858575320447666826743194538297265749099342852220599467440929444018866733513882290715508080640 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (329062596022671121586579226644676852873201939266311750530618087059675080806774870569872207120733000349912580762121257731193631119157683060981167058059264000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((834812142419912240050968494035038476595826274775571489036002548964646436415402353564117111225434270930981686290864707918760830617236231079900945611762865575527 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 3450471406870683939887688991581686756783705966681121101243933912566858575320447666826743194538297265749099342852220599467440929444018866733513882290715508080640) * (329062596022671121586579226644676852873201939266311750530618087059675080806774870569872207120733000349912580762121257731193631119157683060981167058059264000000000000000000000 : Int) = (535791511246696204602173196158644446187240046958923770206630326403215438731467461211792567867161890376536469861890168579216886185389747149998215087819279918492496588465562551 : Int) * 3450471406870683939887688991581686756783705966681121101243933912566858575320447666826743194538297265749099342852220599467440929444018866733513882290715508080640 * 500000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G002082F00LogY * q11EdgeS005G002082F00LogH0)) - ((2 : Rat) * ((q11EdgeS005G002082F00LogY * q11EdgeS005G002082F00LogP6) / ((1 : Rat) - (q11EdgeS005G002082F00LogY ^ 2))))) + ((q11EdgeS005G002082F00LogK : Rat) * L2.lo)) = N3.frac (535791511246696204602173196158644446187240046958923770206630326403215438731467461211792567867161890376536469861890168579216886185389747149998215087819279918492496588465562551) (329062596022671121586579226644676852873201939266311750530618087059675080806774870569872207120733000349912580762121257731193631119157683060981167058059264000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1493872983115890438781705918974459957161987771565961857694423236189241850090866338926863592126408170154976902158647499362205606242709155 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (8962263394469308934773218159952433134503132380989924938295932240433398896936227706043488816982590300647011280135637920694651764789659394113023070884975345664 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (3450471406870683939887688991581686756783705966681121101243933912566858575320447666826743194538297265749099342852220599467440929444018866733513882290715508080640 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((361429833345843338238083452770029356415616656364905081313265699516818926721184656435963833715815614622087337415673555187515325988673864 : Int) * 8962263394469308934773218159952433134503132380989924938295932240433398896936227706043488816982590300647011280135637920694651764789659394113023070884975345664 + (20285486011253740115420503328586180569157346370989580138095315804402369376226391397520262384820548482318955411510979075709277462457309072661234713 : Int) * 1493872983115890438781705918974459957161987771565961857694423236189241850090866338926863592126408170154976902158647499362205606242709155) * (3450471406870683939887688991581686756783705966681121101243933912566858575320447666826743194538297265749099342852220599467440929444018866733513882290715508080640 : Int) = (834812142435532064279633873923912264158837633813822645741664525670979829584792177983811432601524872967293508622250303585624284505532374725993073597712016304537 : Int) * 1493872983115890438781705918974459957161987771565961857694423236189241850090866338926863592126408170154976902158647499362205606242709155 * 8962263394469308934773218159952433134503132380989924938295932240433398896936227706043488816982590300647011280135637920694651764789659394113023070884975345664 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G002082F00LogY * q11EdgeS005G002082F00LogH0)) + ((2 : Rat) * ((q11EdgeS005G002082F00LogY * q11EdgeS005G002082F00LogP6) / ((1 : Rat) - (q11EdgeS005G002082F00LogY ^ 2))))) = N3.frac (834812142435532064279633873923912264158837633813822645741664525670979829584792177983811432601524872967293508622250303585624284505532374725993073597712016304537) (3450471406870683939887688991581686756783705966681121101243933912566858575320447666826743194538297265749099342852220599467440929444018866733513882290715508080640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (3450471406870683939887688991581686756783705966681121101243933912566858575320447666826743194538297265749099342852220599467440929444018866733513882290715508080640 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1400469561842 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (3450471406870683939887688991581686756783705966681121101243933912566858575320447666826743194538297265749099342852220599467440929444018866733513882290715508080640 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((834812142435532064279633873923912264158837633813822645741664525670979829584792177983811432601524872967293508622250303585624284505532374725993073597712016304537 : Int) * 1400469561842 + (1 : Int) * 3450471406870683939887688991581686756783705966681121101243933912566858575320447666826743194538297265749099342852220599467440929444018866733513882290715508080640) * (3450471406870683939887688991581686756783705966681121101243933912566858575320447666826743194538297265749099342852220599467440929444018866733513882290715508080640 : Int) = (834812142437995860352668386415107086688790247461927208347703972027042915829022044510470557934260155219083334998735229939444489105859870637893344673231297538457 : Int) * 3450471406870683939887688991581686756783705966681121101243933912566858575320447666826743194538297265749099342852220599467440929444018866733513882290715508080640 * 1400469561842 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G002082F00LogY * q11EdgeS005G002082F00LogH0)) + ((2 : Rat) * ((q11EdgeS005G002082F00LogY * q11EdgeS005G002082F00LogP6) / ((1 : Rat) - (q11EdgeS005G002082F00LogY ^ 2))))) + ((q11EdgeS005G002082F00LogUp - q11EdgeS005G002082F00LogDown) / q11EdgeS005G002082F00LogDown)) = N3.frac (834812142437995860352668386415107086688790247461927208347703972027042915829022044510470557934260155219083334998735229939444489105859870637893344673231297538457) (3450471406870683939887688991581686756783705966681121101243933912566858575320447666826743194538297265749099342852220599467440929444018866733513882290715508080640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G002082F00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (3450471406870683939887688991581686756783705966681121101243933912566858575320447666826743194538297265749099342852220599467440929444018866733513882290715508080640 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (329062596022671121586579226644676852873201939266311750530618087059675080806774870569872207120733000349912580762121257731193631119157683060981167058059264000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((834812142437995860352668386415107086688790247461927208347703972027042915829022044510470557934260155219083334998735229939444489105859870637893344673231297538457 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 3450471406870683939887688991581686756783705966681121101243933912566858575320447666826743194538297265749099342852220599467440929444018866733513882290715508080640) * (329062596022671121586579226644676852873201939266311750530618087059675080806774870569872207120733000349912580762121257731193631119157683060981167058059264000000000000000000000 : Int) = (535791511248420793025768704275729900934701304003670082617487415922311691326997738346829719571899246526377314502330834449137793890155837615250832057915531377270594481663712329 : Int) * 3450471406870683939887688991581686756783705966681121101243933912566858575320447666826743194538297265749099342852220599467440929444018866733513882290715508080640 * 250000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G002082F00LogY * q11EdgeS005G002082F00LogH0)) + ((2 : Rat) * ((q11EdgeS005G002082F00LogY * q11EdgeS005G002082F00LogP6) / ((1 : Rat) - (q11EdgeS005G002082F00LogY ^ 2))))) + ((q11EdgeS005G002082F00LogUp - q11EdgeS005G002082F00LogDown) / q11EdgeS005G002082F00LogDown)) + ((q11EdgeS005G002082F00LogK : Rat) * L2.hi)) = N3.frac (535791511248420793025768704275729900934701304003670082617487415922311691326997738346829719571899246526377314502330834449137793890155837615250832057915531377270594481663712329) (329062596022671121586579226644676852873201939266311750530618087059675080806774870569872207120733000349912580762121257731193631119157683060981167058059264000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (329062596022671121586579226644676852873201939266311750530618087059675080806774870569872207120733000349912580762121257731193631119157683060981167058059264000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (1790264234829 : Int) * 329062596022671121586579226644676852873201939266311750530618087059675080806774870569872207120733000349912580762121257731193631119157683060981167058059264000000000000000000000 ≤ (535791511246696204602173196158644446187240046958923770206630326403215438731467461211792567867161890376536469861890168579216886185389747149998215087819279918492496588465562551 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (535791511246696204602173196158644446187240046958923770206630326403215438731467461211792567867161890376536469861890168579216886185389747149998215087819279918492496588465562551 : Int) * 1099511627776 < ((1790264234829 : Int)+1) * 329062596022671121586579226644676852873201939266311750530618087059675080806774870569872207120733000349912580762121257731193631119157683060981167058059264000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G002082F00LogY * q11EdgeS005G002082F00LogH0)) - ((2 : Rat) * ((q11EdgeS005G002082F00LogY * q11EdgeS005G002082F00LogP6) / ((1 : Rat) - (q11EdgeS005G002082F00LogY ^ 2))))) + ((q11EdgeS005G002082F00LogK : Rat) * L2.lo))) = N3.frac (1790264234829) 1099511627776 := root129_rdn_cert (1790264234829 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (329062596022671121586579226644676852873201939266311750530618087059675080806774870569872207120733000349912580762121257731193631119157683060981167058059264000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((1790264234835 : Int)-1) * 329062596022671121586579226644676852873201939266311750530618087059675080806774870569872207120733000349912580762121257731193631119157683060981167058059264000000000000000000000 < (535791511248420793025768704275729900934701304003670082617487415922311691326997738346829719571899246526377314502330834449137793890155837615250832057915531377270594481663712329 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (535791511248420793025768704275729900934701304003670082617487415922311691326997738346829719571899246526377314502330834449137793890155837615250832057915531377270594481663712329 : Int) * 1099511627776 ≤ (1790264234835 : Int) * 329062596022671121586579226644676852873201939266311750530618087059675080806774870569872207120733000349912580762121257731193631119157683060981167058059264000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G002082F00LogY * q11EdgeS005G002082F00LogH0)) + ((2 : Rat) * ((q11EdgeS005G002082F00LogY * q11EdgeS005G002082F00LogP6) / ((1 : Rat) - (q11EdgeS005G002082F00LogY ^ 2))))) + ((q11EdgeS005G002082F00LogUp - q11EdgeS005G002082F00LogDown) / q11EdgeS005G002082F00LogDown)) + ((q11EdgeS005G002082F00LogK : Rat) * L2.hi))) = N3.frac (1790264234835) 1099511627776 := root129_rup_cert (1790264234835 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G002082F00LogPositive.lo = N3.frac (1790264234829) (1099511627776) := by simp only [q11EdgeS005G002082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G002082F00LogPositive.hi = N3.frac (1790264234835) (1099511627776) := by simp only [q11EdgeS005G002082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1790264234829 : Int) * 1099511627776 = (1790264234829 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G002082F00LogY * q11EdgeS005G002082F00LogH0)) - ((2 : Rat) * ((q11EdgeS005G002082F00LogY * q11EdgeS005G002082F00LogP6) / ((1 : Rat) - (q11EdgeS005G002082F00LogY ^ 2))))) + ((q11EdgeS005G002082F00LogK : Rat) * L2.lo))) = q11EdgeS005G002082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1790264234835 : Int) * 1099511627776 = (1790264234835 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G002082F00LogY * q11EdgeS005G002082F00LogH0)) + ((2 : Rat) * ((q11EdgeS005G002082F00LogY * q11EdgeS005G002082F00LogP6) / ((1 : Rat) - (q11EdgeS005G002082F00LogY ^ 2))))) + ((q11EdgeS005G002082F00LogUp - q11EdgeS005G002082F00LogDown) / q11EdgeS005G002082F00LogDown)) + ((q11EdgeS005G002082F00LogK : Rat) * L2.hi))) = q11EdgeS005G002082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G002082F00LogValue : QI := ⟨((1790264234829 : Rat) / 1099511627776), ((1790264234835 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G002082F00LogValue_exact : logI q11EdgeS005G002082F00LogArgument = q11EdgeS005G002082F00LogValue := by
  refine q11LogI082_exact q11EdgeS005G002082F00LogArgument q11EdgeS005G002082F00LogK q11EdgeS005G002082F00LogPositive q11EdgeS005G002082F00LogValue q11EdgeS005G002082F00LogK_exact q11EdgeS005G002082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G002082F00LogArgument = N3.frac (1240330960907408129403077882677936712844441) (243446618006775326481245492220636025000000) := by simp only [q11EdgeS005G002082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (243446618006775326481245492220636025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 243446618006775326481245492220636025000000 < (1240330960907408129403077882677936712844441 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G002082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G002082F00LogPositive.lo = N3.frac (1790264234829) (1099511627776) := by simp only [q11EdgeS005G002082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G002082F00LogPositive.hi = N3.frac (1790264234835) (1099511627776) := by simp only [q11EdgeS005G002082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G002082F00LogValue.lo = N3.frac (1790264234829) (1099511627776) := by simp only [q11EdgeS005G002082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G002082F00LogValue.hi = N3.frac (1790264234835) (1099511627776) := by simp only [q11EdgeS005G002082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1790264234829 : Int) * 1099511627776 = (1790264234829 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G002082F00LogPositive.lo = q11EdgeS005G002082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1790264234835 : Int) * 1099511627776 = (1790264234835 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G002082F00LogPositive.hi = q11EdgeS005G002082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G002082F00AtanMagnitude : Rat := ((323843301332053374743 : Rat) / 181493987212500000000)
def q11EdgeS005G002082F00AtanReduced : Rat := ((181493987212500000000 : Rat) / 323843301332053374743)
def q11EdgeS005G002082F00AtanRatio : Rat := ((39144673092946625257 : Rat) / 829180589876606749486)
def q11EdgeS005G002082F00AtanDown : Rat := ((25953347049 : Rat) / 549755813888)
def q11EdgeS005G002082F00AtanUp : Rat := ((51906694099 : Rat) / 1099511627776)
def q11EdgeS005G002082F00AtanIndex : Nat := 2
theorem q11EdgeS005G002082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G002082F00AtanArgument = q11EdgeS005G002082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS005G002082F00AtanArgument = N3.frac (323843301332053374743) (181493987212500000000) := by simp only [q11EdgeS005G002082F00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (181493987212500000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 181493987212500000000 ≤ (323843301332053374743 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G002082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G002082F00AtanMagnitude = N3.frac (323843301332053374743) (181493987212500000000) := by simp only [q11EdgeS005G002082F00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (181493987212500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (181493987212500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (323843301332053374743 : Int) * 181493987212500000000 = (323843301332053374743 : Int) * 181493987212500000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G002082F00AtanArgument = q11EdgeS005G002082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G002082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS005G002082F00AtanMagnitude = q11EdgeS005G002082F00AtanReduced := by
  have hBridge1 : q11EdgeS005G002082F00AtanMagnitude = N3.frac (323843301332053374743) (181493987212500000000) := by simp only [q11EdgeS005G002082F00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (181493987212500000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 181493987212500000000 < (323843301332053374743 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G002082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (181493987212500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (323843301332053374743 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (323843301332053374743 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 181493987212500000000 * (323843301332053374743 : Int) = (181493987212500000000 : Int) * 1 * (323843301332053374743 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G002082F00AtanMagnitude) = N3.frac (181493987212500000000) (323843301332053374743) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G002082F00AtanReduced = N3.frac (181493987212500000000) (323843301332053374743) := by simp only [q11EdgeS005G002082F00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (323843301332053374743 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (323843301332053374743 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (181493987212500000000 : Int) * 323843301332053374743 = (181493987212500000000 : Int) * 323843301332053374743 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G002082F00AtanMagnitude) = q11EdgeS005G002082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G002082F00AtanIndex_exact : atIdx q11EdgeS005G002082F00AtanReduced = q11EdgeS005G002082F00AtanIndex := by
  have hBridge1 : q11EdgeS005G002082F00AtanReduced = N3.frac (181493987212500000000) (323843301332053374743) := by simp only [q11EdgeS005G002082F00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (323843301332053374743 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 323843301332053374743 ≤ (181493987212500000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G002082F00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (323843301332053374743 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 323843301332053374743 ≤ (181493987212500000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G002082F00AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (323843301332053374743 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (181493987212500000000 : Int) * 8 < (5 : Int) * 323843301332053374743 := by decide +kernel
  have hBridge37 : q11EdgeS005G002082F00AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G002082F00AtanIndex]
theorem q11EdgeS005G002082F00AtanRatio_exact : (q11EdgeS005G002082F00AtanReduced - (q11EdgeS005G002082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS005G002082F00AtanReduced * ((q11EdgeS005G002082F00AtanIndex : Rat) / 4)) = q11EdgeS005G002082F00AtanRatio := by
  have hBridge1 : q11EdgeS005G002082F00AtanReduced = N3.frac (181493987212500000000) (323843301332053374743) := by simp only [q11EdgeS005G002082F00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G002082F00AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G002082F00AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G002082F00AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G002082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (323843301332053374743 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (647686602664106749486 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((181493987212500000000 : Int) * 2 - (1 : Int) * 323843301332053374743) * (647686602664106749486 : Int) = (39144673092946625257 : Int) * 323843301332053374743 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G002082F00AtanReduced - ((q11EdgeS005G002082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (39144673092946625257) (647686602664106749486) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (323843301332053374743 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (323843301332053374743 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (181493987212500000000 : Int) * (1 : Int) * (323843301332053374743 : Int) = (90746993606250000000 : Int) * 323843301332053374743 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G002082F00AtanReduced * ((q11EdgeS005G002082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (90746993606250000000) (323843301332053374743) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (323843301332053374743 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (323843301332053374743 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 323843301332053374743 + (90746993606250000000 : Int) * 1) * (323843301332053374743 : Int) = (414590294938303374743 : Int) * 1 * 323843301332053374743 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G002082F00AtanReduced * ((q11EdgeS005G002082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (414590294938303374743) (323843301332053374743) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (647686602664106749486 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (323843301332053374743 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (829180589876606749486 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (414590294938303374743 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (39144673092946625257 : Int) * 323843301332053374743 * (829180589876606749486 : Int) = (39144673092946625257 : Int) * 647686602664106749486 * (414590294938303374743 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G002082F00AtanReduced - ((q11EdgeS005G002082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G002082F00AtanReduced * ((q11EdgeS005G002082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (39144673092946625257) (829180589876606749486) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G002082F00AtanRatio = N3.frac (39144673092946625257) (829180589876606749486) := by simp only [q11EdgeS005G002082F00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (829180589876606749486 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (829180589876606749486 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (39144673092946625257 : Int) * 829180589876606749486 = (39144673092946625257 : Int) * 829180589876606749486 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G002082F00AtanReduced - ((q11EdgeS005G002082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G002082F00AtanReduced * ((q11EdgeS005G002082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G002082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G002082F00AtanDown_exact : rdn q11EdgeS005G002082F00AtanRatio = q11EdgeS005G002082F00AtanDown := by
  have hBridge1 : q11EdgeS005G002082F00AtanRatio = N3.frac (39144673092946625257) (829180589876606749486) := by simp only [q11EdgeS005G002082F00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (829180589876606749486 : Nat) := by decide +kernel
  have hInt3 : (51906694098 : Int) * 829180589876606749486 ≤ (39144673092946625257 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (39144673092946625257 : Int) * 1099511627776 < ((51906694098 : Int)+1) * 829180589876606749486 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G002082F00AtanRatio) = N3.frac (51906694098) 1099511627776 := root129_rdn_cert (51906694098 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G002082F00AtanDown = N3.frac (25953347049) (549755813888) := by simp only [q11EdgeS005G002082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (51906694098 : Int) * 549755813888 = (25953347049 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G002082F00AtanRatio) = q11EdgeS005G002082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G002082F00AtanUp_exact : rup q11EdgeS005G002082F00AtanRatio = q11EdgeS005G002082F00AtanUp := by
  have hBridge1 : q11EdgeS005G002082F00AtanRatio = N3.frac (39144673092946625257) (829180589876606749486) := by simp only [q11EdgeS005G002082F00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (829180589876606749486 : Nat) := by decide +kernel
  have hInt3 : ((51906694099 : Int)-1) * 829180589876606749486 < (39144673092946625257 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (39144673092946625257 : Int) * 1099511627776 ≤ (51906694099 : Int) * 829180589876606749486 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G002082F00AtanRatio) = N3.frac (51906694099) 1099511627776 := root129_rup_cert (51906694099 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G002082F00AtanUp = N3.frac (51906694099) (1099511627776) := by simp only [q11EdgeS005G002082F00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (51906694099 : Int) * 1099511627776 = (51906694099 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G002082F00AtanRatio) = q11EdgeS005G002082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G002082F00AtanH0 : Rat := ((138592163884524171807839083508712573586300365796391161417823686080319629954501365215864092981612591415019253490018791019 : Rat) / (55 * 2 ^ 390))
def q11EdgeS005G002082F00AtanH1 : Rat := ((458290791437539177050478382538766690877464311004492298383622602495251878205118984787076783498703 : Rat) / (165 * 2 ^ 312))
def q11EdgeS005G002082F00AtanH2 : Rat := ((303194248911878981251557677673079191570067132780018866081125913671413259 : Rat) / (55 * 2 ^ 234))
def q11EdgeS005G002082F00AtanH3 : Rat := ((1003043846490078710189381613239928369008437021671 : Rat) / (77 * 2 ^ 156))
def q11EdgeS005G002082F00AtanH4 : Rat := ((3318483817932817697366375 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G002082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G002082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G002082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G002082F00AtanP1 : Rat := ((673576223045837008401 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G002082F00AtanP2 : Rat := ((453704928252695166986830730185153344576801 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G002082F00AtanP3 : Rat := ((305604851949732876757237624598515138551720989143463075226705201 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G002082F00AtanP4 : Rat := ((205848161920783269151270874192187117070265336674998777303545904797435604277787393601 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G002082F00AtanP5 : Rat := ((138654427427529083563798802092868621625622046059082777690211587422501616180443877375313401321180930642001 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G002082F00AtanP6 : Rat := ((93394325535218150484386472067624618100807173201651940242982371350223587746371825903237837842365515367830853559301398160450401 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G002082F00AtanH6_exact : hsum (-q11EdgeS005G002082F00AtanDown ^ 2) 6 0 = q11EdgeS005G002082F00AtanH6 := by
  have hBridge1 : q11EdgeS005G002082F00AtanDown = N3.frac (25953347049) (549755813888) := by simp only [q11EdgeS005G002082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25953347049 : Int) * (25953347049 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (673576223045837008401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G002082F00AtanDown * q11EdgeS005G002082F00AtanDown) = N3.frac (673576223045837008401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082F00AtanDown ^ 2) = (q11EdgeS005G002082F00AtanDown * q11EdgeS005G002082F00AtanDown) := pow_two q11EdgeS005G002082F00AtanDown
  have hBridge8 : (q11EdgeS005G002082F00AtanDown ^ 2) = N3.frac (673576223045837008401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G002082F00AtanDown ^ 2)) = N3.frac (-673576223045837008401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (673576223045837008401) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G002082F00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G002082F00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G002082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G002082F00AtanH5_exact : hsum (-q11EdgeS005G002082F00AtanDown ^ 2) 5 1 = q11EdgeS005G002082F00AtanH5 := by
  have hBridge1 : q11EdgeS005G002082F00AtanDown = N3.frac (25953347049) (549755813888) := by simp only [q11EdgeS005G002082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25953347049 : Int) * (25953347049 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (673576223045837008401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G002082F00AtanDown * q11EdgeS005G002082F00AtanDown) = N3.frac (673576223045837008401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082F00AtanDown ^ 2) = (q11EdgeS005G002082F00AtanDown * q11EdgeS005G002082F00AtanDown) := pow_two q11EdgeS005G002082F00AtanDown
  have hBridge8 : (q11EdgeS005G002082F00AtanDown ^ 2) = N3.frac (673576223045837008401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G002082F00AtanDown ^ 2)) = N3.frac (-673576223045837008401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (673576223045837008401) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G002082F00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G002082F00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G002082F00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G002082F00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-673576223045837008401 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G002082F00AtanDown ^ 2)) * q11EdgeS005G002082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G002082F00AtanDown ^ 2)) * q11EdgeS005G002082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G002082F00AtanDown ^ 2)) * q11EdgeS005G002082F00AtanH6)) = q11EdgeS005G002082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G002082F00AtanDown ^ 2) 5 0 q11EdgeS005G002082F00AtanH6 q11EdgeS005G002082F00AtanH5 q11EdgeS005G002082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_69323d002a9d37ba : q11EdgeS005G002082F00AtanH4 = N3.frac (3318483817932817697366375) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G002082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082F00AtanH4_exact : hsum (-q11EdgeS005G002082F00AtanDown ^ 2) 4 2 = q11EdgeS005G002082F00AtanH4 := by
  have hBridge1 : q11EdgeS005G002082F00AtanDown = N3.frac (25953347049) (549755813888) := by simp only [q11EdgeS005G002082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25953347049 : Int) * (25953347049 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (673576223045837008401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G002082F00AtanDown * q11EdgeS005G002082F00AtanDown) = N3.frac (673576223045837008401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082F00AtanDown ^ 2) = (q11EdgeS005G002082F00AtanDown * q11EdgeS005G002082F00AtanDown) := pow_two q11EdgeS005G002082F00AtanDown
  have hBridge8 : (q11EdgeS005G002082F00AtanDown ^ 2) = N3.frac (673576223045837008401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G002082F00AtanDown ^ 2)) = N3.frac (-673576223045837008401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (673576223045837008401) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G002082F00AtanH4 = N3.frac (3318483817932817697366375) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_69323d002a9d37ba
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G002082F00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G002082F00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-673576223045837008401 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-673576223045837008401 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G002082F00AtanDown ^ 2)) * q11EdgeS005G002082F00AtanH5) = N3.frac (-673576223045837008401) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-673576223045837008401 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3318483817932817697366375 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G002082F00AtanDown ^ 2)) * q11EdgeS005G002082F00AtanH5)) = N3.frac (3318483817932817697366375) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3318483817932817697366375 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3318483817932817697366375 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G002082F00AtanDown ^ 2)) * q11EdgeS005G002082F00AtanH5)) = q11EdgeS005G002082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G002082F00AtanDown ^ 2) 4 1 q11EdgeS005G002082F00AtanH5 q11EdgeS005G002082F00AtanH4 q11EdgeS005G002082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b9629bb8fb524a49 : q11EdgeS005G002082F00AtanH3 = N3.frac (1003043846490078710189381613239928369008437021671) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G002082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082F00AtanH3_exact : hsum (-q11EdgeS005G002082F00AtanDown ^ 2) 3 3 = q11EdgeS005G002082F00AtanH3 := by
  have hBridge1 : q11EdgeS005G002082F00AtanDown = N3.frac (25953347049) (549755813888) := by simp only [q11EdgeS005G002082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25953347049 : Int) * (25953347049 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (673576223045837008401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G002082F00AtanDown * q11EdgeS005G002082F00AtanDown) = N3.frac (673576223045837008401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082F00AtanDown ^ 2) = (q11EdgeS005G002082F00AtanDown * q11EdgeS005G002082F00AtanDown) := pow_two q11EdgeS005G002082F00AtanDown
  have hBridge8 : (q11EdgeS005G002082F00AtanDown ^ 2) = N3.frac (673576223045837008401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G002082F00AtanDown ^ 2)) = N3.frac (-673576223045837008401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (673576223045837008401) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G002082F00AtanH3 = N3.frac (1003043846490078710189381613239928369008437021671) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b9629bb8fb524a49
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G002082F00AtanH4 = N3.frac (3318483817932817697366375) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_69323d002a9d37ba
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-673576223045837008401 : Int) * (3318483817932817697366375 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-248361310702435153664529893216601000716657375 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G002082F00AtanDown ^ 2)) * q11EdgeS005G002082F00AtanH4) = N3.frac (-248361310702435153664529893216601000716657375) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-248361310702435153664529893216601000716657375 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1003043846490078710189381613239928369008437021671 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G002082F00AtanDown ^ 2)) * q11EdgeS005G002082F00AtanH4)) = N3.frac (1003043846490078710189381613239928369008437021671) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1003043846490078710189381613239928369008437021671 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1003043846490078710189381613239928369008437021671 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G002082F00AtanDown ^ 2)) * q11EdgeS005G002082F00AtanH4)) = q11EdgeS005G002082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G002082F00AtanDown ^ 2) 3 2 q11EdgeS005G002082F00AtanH4 q11EdgeS005G002082F00AtanH3 q11EdgeS005G002082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_449349fc3ca5b883 : q11EdgeS005G002082F00AtanH2 = N3.frac (303194248911878981251557677673079191570067132780018866081125913671413259) (((55 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G002082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082F00AtanH2_exact : hsum (-q11EdgeS005G002082F00AtanDown ^ 2) 2 4 = q11EdgeS005G002082F00AtanH2 := by
  have hBridge1 : q11EdgeS005G002082F00AtanDown = N3.frac (25953347049) (549755813888) := by simp only [q11EdgeS005G002082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25953347049 : Int) * (25953347049 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (673576223045837008401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G002082F00AtanDown * q11EdgeS005G002082F00AtanDown) = N3.frac (673576223045837008401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082F00AtanDown ^ 2) = (q11EdgeS005G002082F00AtanDown * q11EdgeS005G002082F00AtanDown) := pow_two q11EdgeS005G002082F00AtanDown
  have hBridge8 : (q11EdgeS005G002082F00AtanDown ^ 2) = N3.frac (673576223045837008401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G002082F00AtanDown ^ 2)) = N3.frac (-673576223045837008401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (673576223045837008401) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G002082F00AtanH2 = N3.frac (303194248911878981251557677673079191570067132780018866081125913671413259) (((55 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_449349fc3ca5b883
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G002082F00AtanH3 = N3.frac (1003043846490078710189381613239928369008437021671) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b9629bb8fb524a49
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-673576223045837008401 : Int) * (1003043846490078710189381613239928369008437021671 : Int) * (((11 * 2 ^ 234 : Nat) : Int) : Int) = (-96518069381165079114316053421985667556332399095628469205030435151153 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G002082F00AtanDown ^ 2)) * q11EdgeS005G002082F00AtanH3) = N3.frac (-96518069381165079114316053421985667556332399095628469205030435151153) (((11 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 234 : Nat) : Int) + (-96518069381165079114316053421985667556332399095628469205030435151153 : Int) * 5) * (((55 * 2 ^ 234 : Nat) : Int) : Int) = (303194248911878981251557677673079191570067132780018866081125913671413259 : Int) * 5 * ((11 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G002082F00AtanDown ^ 2)) * q11EdgeS005G002082F00AtanH3)) = N3.frac (303194248911878981251557677673079191570067132780018866081125913671413259) (((55 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (303194248911878981251557677673079191570067132780018866081125913671413259 : Int) * ((55 * 2 ^ 234 : Nat) : Int) = (303194248911878981251557677673079191570067132780018866081125913671413259 : Int) * ((55 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G002082F00AtanDown ^ 2)) * q11EdgeS005G002082F00AtanH3)) = q11EdgeS005G002082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G002082F00AtanDown ^ 2) 2 3 q11EdgeS005G002082F00AtanH3 q11EdgeS005G002082F00AtanH2 q11EdgeS005G002082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_2e4d4094e76b20de : q11EdgeS005G002082F00AtanH1 = N3.frac (458290791437539177050478382538766690877464311004492298383622602495251878205118984787076783498703) (((165 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G002082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082F00AtanH1_exact : hsum (-q11EdgeS005G002082F00AtanDown ^ 2) 1 5 = q11EdgeS005G002082F00AtanH1 := by
  have hBridge1 : q11EdgeS005G002082F00AtanDown = N3.frac (25953347049) (549755813888) := by simp only [q11EdgeS005G002082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25953347049 : Int) * (25953347049 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (673576223045837008401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G002082F00AtanDown * q11EdgeS005G002082F00AtanDown) = N3.frac (673576223045837008401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082F00AtanDown ^ 2) = (q11EdgeS005G002082F00AtanDown * q11EdgeS005G002082F00AtanDown) := pow_two q11EdgeS005G002082F00AtanDown
  have hBridge8 : (q11EdgeS005G002082F00AtanDown ^ 2) = N3.frac (673576223045837008401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G002082F00AtanDown ^ 2)) = N3.frac (-673576223045837008401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (673576223045837008401) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G002082F00AtanH1 = N3.frac (458290791437539177050478382538766690877464311004492298383622602495251878205118984787076783498703) (((165 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_2e4d4094e76b20de
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G002082F00AtanH2 = N3.frac (303194248911878981251557677673079191570067132780018866081125913671413259) (((55 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_449349fc3ca5b883
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((55 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-673576223045837008401 : Int) * (303194248911878981251557677673079191570067132780018866081125913671413259 : Int) * (((55 * 2 ^ 312 : Nat) : Int) : Int) = (-204224437031282821359020715366007081403496240189940053229039311767713668521836127306325788859 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((55 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G002082F00AtanDown ^ 2)) * q11EdgeS005G002082F00AtanH2) = N3.frac (-204224437031282821359020715366007081403496240189940053229039311767713668521836127306325788859) (((55 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((55 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((165 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 312 : Nat) : Int) + (-204224437031282821359020715366007081403496240189940053229039311767713668521836127306325788859 : Int) * 3) * (((165 * 2 ^ 312 : Nat) : Int) : Int) = (458290791437539177050478382538766690877464311004492298383622602495251878205118984787076783498703 : Int) * 3 * ((55 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G002082F00AtanDown ^ 2)) * q11EdgeS005G002082F00AtanH2)) = N3.frac (458290791437539177050478382538766690877464311004492298383622602495251878205118984787076783498703) (((165 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((165 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt31 : (((165 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt32 : (458290791437539177050478382538766690877464311004492298383622602495251878205118984787076783498703 : Int) * ((165 * 2 ^ 312 : Nat) : Int) = (458290791437539177050478382538766690877464311004492298383622602495251878205118984787076783498703 : Int) * ((165 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G002082F00AtanDown ^ 2)) * q11EdgeS005G002082F00AtanH2)) = q11EdgeS005G002082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G002082F00AtanDown ^ 2) 1 4 q11EdgeS005G002082F00AtanH2 q11EdgeS005G002082F00AtanH1 q11EdgeS005G002082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_37a52b4e6b326b95 : q11EdgeS005G002082F00AtanH0 = N3.frac (138592163884524171807839083508712573586300365796391161417823686080319629954501365215864092981612591415019253490018791019) (((55 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G002082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082F00AtanH0_exact : hsum (-q11EdgeS005G002082F00AtanDown ^ 2) 0 6 = q11EdgeS005G002082F00AtanH0 := by
  have hBridge1 : q11EdgeS005G002082F00AtanDown = N3.frac (25953347049) (549755813888) := by simp only [q11EdgeS005G002082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25953347049 : Int) * (25953347049 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (673576223045837008401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G002082F00AtanDown * q11EdgeS005G002082F00AtanDown) = N3.frac (673576223045837008401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082F00AtanDown ^ 2) = (q11EdgeS005G002082F00AtanDown * q11EdgeS005G002082F00AtanDown) := pow_two q11EdgeS005G002082F00AtanDown
  have hBridge8 : (q11EdgeS005G002082F00AtanDown ^ 2) = N3.frac (673576223045837008401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G002082F00AtanDown ^ 2)) = N3.frac (-673576223045837008401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (673576223045837008401) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G002082F00AtanH0 = N3.frac (138592163884524171807839083508712573586300365796391161417823686080319629954501365215864092981612591415019253490018791019) (((55 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_37a52b4e6b326b95
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G002082F00AtanH1 = N3.frac (458290791437539177050478382538766690877464311004492298383622602495251878205118984787076783498703) (((165 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_2e4d4094e76b20de
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((165 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt22 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-673576223045837008401 : Int) * (458290791437539177050478382538766690877464311004492298383622602495251878205118984787076783498703 : Int) * (((55 * 2 ^ 390 : Nat) : Int) : Int) = (-102897926784395019383137643792947007580316435647210853354306702625310681168816136314124235582311640620077035861201301 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((165 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G002082F00AtanDown ^ 2)) * q11EdgeS005G002082F00AtanH1) = N3.frac (-102897926784395019383137643792947007580316435647210853354306702625310681168816136314124235582311640620077035861201301) (((55 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 390 : Nat) : Int) + (-102897926784395019383137643792947007580316435647210853354306702625310681168816136314124235582311640620077035861201301 : Int) * 1) * (((55 * 2 ^ 390 : Nat) : Int) : Int) = (138592163884524171807839083508712573586300365796391161417823686080319629954501365215864092981612591415019253490018791019 : Int) * 1 * ((55 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G002082F00AtanDown ^ 2)) * q11EdgeS005G002082F00AtanH1)) = N3.frac (138592163884524171807839083508712573586300365796391161417823686080319629954501365215864092981612591415019253490018791019) (((55 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (138592163884524171807839083508712573586300365796391161417823686080319629954501365215864092981612591415019253490018791019 : Int) * ((55 * 2 ^ 390 : Nat) : Int) = (138592163884524171807839083508712573586300365796391161417823686080319629954501365215864092981612591415019253490018791019 : Int) * ((55 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G002082F00AtanDown ^ 2)) * q11EdgeS005G002082F00AtanH1)) = q11EdgeS005G002082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G002082F00AtanDown ^ 2) 0 5 q11EdgeS005G002082F00AtanH1 q11EdgeS005G002082F00AtanH0 q11EdgeS005G002082F00AtanH1_exact hBridge33
theorem q11EdgeS005G002082F00AtanP0_exact : (q11EdgeS005G002082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G002082F00AtanP0 := by
  have hBridge1 : q11EdgeS005G002082F00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G002082F00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G002082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_035b5d17b7ec4e78 : q11EdgeS005G002082F00AtanP1 = N3.frac (673576223045837008401) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G002082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082F00AtanP1_exact : (q11EdgeS005G002082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G002082F00AtanP1 := by
  have hBridge1 : q11EdgeS005G002082F00AtanP1 = N3.frac (673576223045837008401) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_035b5d17b7ec4e78
  have hBridge2 : q11EdgeS005G002082F00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G002082F00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G002082F00AtanDown = N3.frac (25953347049) (549755813888) := by simp only [q11EdgeS005G002082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25953347049 : Int) * (25953347049 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (673576223045837008401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G002082F00AtanDown * q11EdgeS005G002082F00AtanDown) = N3.frac (673576223045837008401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082F00AtanDown ^ 2) = (q11EdgeS005G002082F00AtanDown * q11EdgeS005G002082F00AtanDown) := pow_two q11EdgeS005G002082F00AtanDown
  have hBridge10 : (q11EdgeS005G002082F00AtanDown ^ 2) = N3.frac (673576223045837008401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (673576223045837008401 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (673576223045837008401 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G002082F00AtanP0 * (q11EdgeS005G002082F00AtanDown ^ 2)) = N3.frac (673576223045837008401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (673576223045837008401 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (673576223045837008401 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G002082F00AtanP0 * (q11EdgeS005G002082F00AtanDown ^ 2)) = q11EdgeS005G002082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082F00AtanDown ^ 2) 0 q11EdgeS005G002082F00AtanP0 q11EdgeS005G002082F00AtanP1 q11EdgeS005G002082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_4f9efae66292ee56 : q11EdgeS005G002082F00AtanP2 = N3.frac (453704928252695166986830730185153344576801) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G002082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082F00AtanP2_exact : (q11EdgeS005G002082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G002082F00AtanP2 := by
  have hBridge1 : q11EdgeS005G002082F00AtanP2 = N3.frac (453704928252695166986830730185153344576801) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_4f9efae66292ee56
  have hBridge2 : q11EdgeS005G002082F00AtanP1 = N3.frac (673576223045837008401) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_035b5d17b7ec4e78
  have hBridge3 : q11EdgeS005G002082F00AtanDown = N3.frac (25953347049) (549755813888) := by simp only [q11EdgeS005G002082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25953347049 : Int) * (25953347049 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (673576223045837008401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G002082F00AtanDown * q11EdgeS005G002082F00AtanDown) = N3.frac (673576223045837008401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082F00AtanDown ^ 2) = (q11EdgeS005G002082F00AtanDown * q11EdgeS005G002082F00AtanDown) := pow_two q11EdgeS005G002082F00AtanDown
  have hBridge10 : (q11EdgeS005G002082F00AtanDown ^ 2) = N3.frac (673576223045837008401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (673576223045837008401 : Int) * (673576223045837008401 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (453704928252695166986830730185153344576801 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G002082F00AtanP1 * (q11EdgeS005G002082F00AtanDown ^ 2)) = N3.frac (453704928252695166986830730185153344576801) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (453704928252695166986830730185153344576801 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (453704928252695166986830730185153344576801 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G002082F00AtanP1 * (q11EdgeS005G002082F00AtanDown ^ 2)) = q11EdgeS005G002082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082F00AtanDown ^ 2) 1 q11EdgeS005G002082F00AtanP1 q11EdgeS005G002082F00AtanP2 q11EdgeS005G002082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e758cfdd76b6cdba : q11EdgeS005G002082F00AtanP3 = N3.frac (305604851949732876757237624598515138551720989143463075226705201) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G002082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082F00AtanP3_exact : (q11EdgeS005G002082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G002082F00AtanP3 := by
  have hBridge1 : q11EdgeS005G002082F00AtanP3 = N3.frac (305604851949732876757237624598515138551720989143463075226705201) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e758cfdd76b6cdba
  have hBridge2 : q11EdgeS005G002082F00AtanP2 = N3.frac (453704928252695166986830730185153344576801) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_4f9efae66292ee56
  have hBridge3 : q11EdgeS005G002082F00AtanDown = N3.frac (25953347049) (549755813888) := by simp only [q11EdgeS005G002082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25953347049 : Int) * (25953347049 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (673576223045837008401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G002082F00AtanDown * q11EdgeS005G002082F00AtanDown) = N3.frac (673576223045837008401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082F00AtanDown ^ 2) = (q11EdgeS005G002082F00AtanDown * q11EdgeS005G002082F00AtanDown) := pow_two q11EdgeS005G002082F00AtanDown
  have hBridge10 : (q11EdgeS005G002082F00AtanDown ^ 2) = N3.frac (673576223045837008401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (453704928252695166986830730185153344576801 : Int) * (673576223045837008401 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (305604851949732876757237624598515138551720989143463075226705201 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G002082F00AtanP2 * (q11EdgeS005G002082F00AtanDown ^ 2)) = N3.frac (305604851949732876757237624598515138551720989143463075226705201) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (305604851949732876757237624598515138551720989143463075226705201 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (305604851949732876757237624598515138551720989143463075226705201 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G002082F00AtanP2 * (q11EdgeS005G002082F00AtanDown ^ 2)) = q11EdgeS005G002082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082F00AtanDown ^ 2) 2 q11EdgeS005G002082F00AtanP2 q11EdgeS005G002082F00AtanP3 q11EdgeS005G002082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_8a1d133b0cdcd51d : q11EdgeS005G002082F00AtanP4 = N3.frac (205848161920783269151270874192187117070265336674998777303545904797435604277787393601) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G002082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082F00AtanP4_exact : (q11EdgeS005G002082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G002082F00AtanP4 := by
  have hBridge1 : q11EdgeS005G002082F00AtanP4 = N3.frac (205848161920783269151270874192187117070265336674998777303545904797435604277787393601) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_8a1d133b0cdcd51d
  have hBridge2 : q11EdgeS005G002082F00AtanP3 = N3.frac (305604851949732876757237624598515138551720989143463075226705201) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e758cfdd76b6cdba
  have hBridge3 : q11EdgeS005G002082F00AtanDown = N3.frac (25953347049) (549755813888) := by simp only [q11EdgeS005G002082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25953347049 : Int) * (25953347049 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (673576223045837008401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G002082F00AtanDown * q11EdgeS005G002082F00AtanDown) = N3.frac (673576223045837008401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082F00AtanDown ^ 2) = (q11EdgeS005G002082F00AtanDown * q11EdgeS005G002082F00AtanDown) := pow_two q11EdgeS005G002082F00AtanDown
  have hBridge10 : (q11EdgeS005G002082F00AtanDown ^ 2) = N3.frac (673576223045837008401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (305604851949732876757237624598515138551720989143463075226705201 : Int) * (673576223045837008401 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (205848161920783269151270874192187117070265336674998777303545904797435604277787393601 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G002082F00AtanP3 * (q11EdgeS005G002082F00AtanDown ^ 2)) = N3.frac (205848161920783269151270874192187117070265336674998777303545904797435604277787393601) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (205848161920783269151270874192187117070265336674998777303545904797435604277787393601 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (205848161920783269151270874192187117070265336674998777303545904797435604277787393601 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G002082F00AtanP3 * (q11EdgeS005G002082F00AtanDown ^ 2)) = q11EdgeS005G002082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082F00AtanDown ^ 2) 3 q11EdgeS005G002082F00AtanP3 q11EdgeS005G002082F00AtanP4 q11EdgeS005G002082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_a8281cc01e4da486 : q11EdgeS005G002082F00AtanP5 = N3.frac (138654427427529083563798802092868621625622046059082777690211587422501616180443877375313401321180930642001) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G002082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082F00AtanP5_exact : (q11EdgeS005G002082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G002082F00AtanP5 := by
  have hBridge1 : q11EdgeS005G002082F00AtanP5 = N3.frac (138654427427529083563798802092868621625622046059082777690211587422501616180443877375313401321180930642001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_a8281cc01e4da486
  have hBridge2 : q11EdgeS005G002082F00AtanP4 = N3.frac (205848161920783269151270874192187117070265336674998777303545904797435604277787393601) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_8a1d133b0cdcd51d
  have hBridge3 : q11EdgeS005G002082F00AtanDown = N3.frac (25953347049) (549755813888) := by simp only [q11EdgeS005G002082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25953347049 : Int) * (25953347049 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (673576223045837008401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G002082F00AtanDown * q11EdgeS005G002082F00AtanDown) = N3.frac (673576223045837008401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082F00AtanDown ^ 2) = (q11EdgeS005G002082F00AtanDown * q11EdgeS005G002082F00AtanDown) := pow_two q11EdgeS005G002082F00AtanDown
  have hBridge10 : (q11EdgeS005G002082F00AtanDown ^ 2) = N3.frac (673576223045837008401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (205848161920783269151270874192187117070265336674998777303545904797435604277787393601 : Int) * (673576223045837008401 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (138654427427529083563798802092868621625622046059082777690211587422501616180443877375313401321180930642001 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G002082F00AtanP4 * (q11EdgeS005G002082F00AtanDown ^ 2)) = N3.frac (138654427427529083563798802092868621625622046059082777690211587422501616180443877375313401321180930642001) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (138654427427529083563798802092868621625622046059082777690211587422501616180443877375313401321180930642001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (138654427427529083563798802092868621625622046059082777690211587422501616180443877375313401321180930642001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G002082F00AtanP4 * (q11EdgeS005G002082F00AtanDown ^ 2)) = q11EdgeS005G002082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082F00AtanDown ^ 2) 4 q11EdgeS005G002082F00AtanP4 q11EdgeS005G002082F00AtanP5 q11EdgeS005G002082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_180424c78766ecc1 : q11EdgeS005G002082F00AtanP6 = N3.frac (93394325535218150484386472067624618100807173201651940242982371350223587746371825903237837842365515367830853559301398160450401) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G002082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082F00AtanP6_exact : (q11EdgeS005G002082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G002082F00AtanP6 := by
  have hBridge1 : q11EdgeS005G002082F00AtanP6 = N3.frac (93394325535218150484386472067624618100807173201651940242982371350223587746371825903237837842365515367830853559301398160450401) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_180424c78766ecc1
  have hBridge2 : q11EdgeS005G002082F00AtanP5 = N3.frac (138654427427529083563798802092868621625622046059082777690211587422501616180443877375313401321180930642001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_a8281cc01e4da486
  have hBridge3 : q11EdgeS005G002082F00AtanDown = N3.frac (25953347049) (549755813888) := by simp only [q11EdgeS005G002082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25953347049 : Int) * (25953347049 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (673576223045837008401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G002082F00AtanDown * q11EdgeS005G002082F00AtanDown) = N3.frac (673576223045837008401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082F00AtanDown ^ 2) = (q11EdgeS005G002082F00AtanDown * q11EdgeS005G002082F00AtanDown) := pow_two q11EdgeS005G002082F00AtanDown
  have hBridge10 : (q11EdgeS005G002082F00AtanDown ^ 2) = N3.frac (673576223045837008401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (138654427427529083563798802092868621625622046059082777690211587422501616180443877375313401321180930642001 : Int) * (673576223045837008401 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (93394325535218150484386472067624618100807173201651940242982371350223587746371825903237837842365515367830853559301398160450401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G002082F00AtanP5 * (q11EdgeS005G002082F00AtanDown ^ 2)) = N3.frac (93394325535218150484386472067624618100807173201651940242982371350223587746371825903237837842365515367830853559301398160450401) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (93394325535218150484386472067624618100807173201651940242982371350223587746371825903237837842365515367830853559301398160450401 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (93394325535218150484386472067624618100807173201651940242982371350223587746371825903237837842365515367830853559301398160450401 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G002082F00AtanP5 * (q11EdgeS005G002082F00AtanDown ^ 2)) = q11EdgeS005G002082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082F00AtanDown ^ 2) 5 q11EdgeS005G002082F00AtanP5 q11EdgeS005G002082F00AtanP6 q11EdgeS005G002082F00AtanP5_exact hBridge19
def q11EdgeS005G002082F00AtanSeries : QI := ⟨((14132372104941165286132044215781781801518003270661101985751001084972755362167457371720077905908081614983062237820964852984030626127839532582669973292640337 : Rat) / (715 * 2 ^ 507)), ((14132372105213632619835230977273819835110695542694445528672046046396570819990686713195076500785940392183988687730113711163757077672847409274952868103395247 : Rat) / (715 * 2 ^ 507))⟩
def q11EdgeS005G002082F00AtanShifted : QI := ⟨((14594292762130407438867658482098505478716089835689707922616031123930951562233505538953593664581657977616980232603032449943205926255481536180117546811154190045818087943553 : Rat) / (68187713623046875 * 2 ^ 507)), ((2918858552431278389743494149688261370583311568232893317489284259024579837809798111107276746067973719555680655910079749087498599513417057937757030978781938571683465970611 : Rat) / (13637542724609375 * 2 ^ 507))⟩
def q11EdgeS005G002082F00AtanPositive : QI := ⟨((6056747915536114083739334094617216082033811143019248360759639323670351785060637487156846962583086296986465311506002954289481348193882396197560340974736377456142721301581 : Rat) / (13637542724609375 * 2 ^ 507)), ((30283739577706554928689333953091341588877545609806335758779642640552055631981987474839481889442034579870454811753566459541967492649131301560165012323521622028928686871167 : Rat) / (68187713623046875 * 2 ^ 507))⟩
def q11EdgeS005G002082F00AtanValue : QI := ⟨((1165454704391 : Rat) / 1099511627776), ((1165454704393 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_335c2cafdbf89cd6 : q11EdgeS005G002082F00AtanSeries.lo = N3.frac (14132372104941165286132044215781781801518003270661101985751001084972755362167457371720077905908081614983062237820964852984030626127839532582669973292640337) (((715 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G002082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ee9b0f5c9543dc94 : q11EdgeS005G002082F00AtanSeries.hi = N3.frac (14132372105213632619835230977273819835110695542694445528672046046396570819990686713195076500785940392183988687730113711163757077672847409274952868103395247) (((715 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G002082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082F00AtanSeries_exact : atser q11EdgeS005G002082F00AtanRatio = q11EdgeS005G002082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G002082F00AtanRatio q11EdgeS005G002082F00AtanDown q11EdgeS005G002082F00AtanUp q11EdgeS005G002082F00AtanH0 q11EdgeS005G002082F00AtanP6 q11EdgeS005G002082F00AtanSeries
    q11EdgeS005G002082F00AtanDown_exact q11EdgeS005G002082F00AtanUp_exact q11EdgeS005G002082F00AtanH0_exact q11EdgeS005G002082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G002082F00AtanDown = N3.frac (25953347049) (549755813888) := by simp only [q11EdgeS005G002082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G002082F00AtanUp = N3.frac (51906694099) (1099511627776) := by simp only [q11EdgeS005G002082F00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G002082F00AtanH0 = N3.frac (138592163884524171807839083508712573586300365796391161417823686080319629954501365215864092981612591415019253490018791019) (((55 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_37a52b4e6b326b95
  have hBridge7 : q11EdgeS005G002082F00AtanP6 = N3.frac (93394325535218150484386472067624618100807173201651940242982371350223587746371825903237837842365515367830853559301398160450401) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_180424c78766ecc1
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 549755813888 ≤ (25953347049 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G002082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : (((55 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt15 : (25953347049 : Int) * (138592163884524171807839083508712573586300365796391161417823686080319629954501365215864092981612591415019253490018791019 : Int) * (((55 * 2 ^ 429 : Nat) : Int) : Int) = (3596930527566939791158149473047710037475203945469389084032957019134965845056430011191617605569396760662232676843362140847511352931 : Int) * 549755813888 * ((55 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G002082F00AtanDown * q11EdgeS005G002082F00AtanH0) = N3.frac (3596930527566939791158149473047710037475203945469389084032957019134965845056430011191617605569396760662232676843362140847511352931) (((55 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (25953347049 : Int) * (93394325535218150484386472067624618100807173201651940242982371350223587746371825903237837842365515367830853559301398160450401 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (2423895343022799331445189565411806310626335833131125265230330870441347496527491788262539498311297575451057032754446088449099443304216649 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G002082F00AtanDown * q11EdgeS005G002082F00AtanP6) = N3.frac (2423895343022799331445189565411806310626335833131125265230330870441347496527491788262539498311297575451057032754446088449099443304216649) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (2423895343022799331445189565411806310626335833131125265230330870441347496527491788262539498311297575451057032754446088449099443304216649 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (2423895343022799331445189565411806310626335833131125265230330870441347496527491788262539498311297575451057032754446088449099443304216649 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G002082F00AtanDown * q11EdgeS005G002082F00AtanP6) / (13 : Rat)) = N3.frac (2423895343022799331445189565411806310626335833131125265230330870441347496527491788262539498311297575451057032754446088449099443304216649) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((55 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : ((3596930527566939791158149473047710037475203945469389084032957019134965845056430011191617605569396760662232676843362140847511352931 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (2423895343022799331445189565411806310626335833131125265230330870441347496527491788262539498311297575451057032754446088449099443304216649 : Int) * ((55 * 2 ^ 429 : Nat) : Int)) * (((715 * 2 ^ 507 : Nat) : Int) : Int) = (14132372104941165286132044215781781801518003270661101985751001084972755362167457371720077905908081614983062237820964852984030626127839532582669973292640337 : Int) * ((55 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G002082F00AtanDown * q11EdgeS005G002082F00AtanH0) - ((q11EdgeS005G002082F00AtanDown * q11EdgeS005G002082F00AtanP6) / (13 : Rat))) = N3.frac (14132372104941165286132044215781781801518003270661101985751001084972755362167457371720077905908081614983062237820964852984030626127839532582669973292640337) (((715 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((55 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt37 : ((3596930527566939791158149473047710037475203945469389084032957019134965845056430011191617605569396760662232676843362140847511352931 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (2423895343022799331445189565411806310626335833131125265230330870441347496527491788262539498311297575451057032754446088449099443304216649 : Int) * ((55 * 2 ^ 429 : Nat) : Int)) * (((715 * 2 ^ 507 : Nat) : Int) : Int) = (14132372104941165552760531948289708260488855465959796154647942729396534537503853120268302523932178323862407052063698152600304229116909261983608736756471727 : Int) * ((55 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G002082F00AtanDown * q11EdgeS005G002082F00AtanH0) + ((q11EdgeS005G002082F00AtanDown * q11EdgeS005G002082F00AtanP6) / (13 : Rat))) = N3.frac (14132372104941165552760531948289708260488855465959796154647942729396534537503853120268302523932178323862407052063698152600304229116909261983608736756471727) (((715 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((51906694099 : Int) * 549755813888 - (25953347049 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge43 : (q11EdgeS005G002082F00AtanUp - q11EdgeS005G002082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt47 : ((14132372104941165552760531948289708260488855465959796154647942729396534537503853120268302523932178323862407052063698152600304229116909261983608736756471727 : Int) * 1099511627776 + (1 : Int) * ((715 * 2 ^ 507 : Nat) : Int)) * (((715 * 2 ^ 507 : Nat) : Int) : Int) = (14132372105213632619835230977273819835110695542694445528672046046396570819990686713195076500785940392183988687730113711163757077672847409274952868103395247 : Int) * ((715 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G002082F00AtanDown * q11EdgeS005G002082F00AtanH0) + ((q11EdgeS005G002082F00AtanDown * q11EdgeS005G002082F00AtanP6) / (13 : Rat))) + (q11EdgeS005G002082F00AtanUp - q11EdgeS005G002082F00AtanDown)) = N3.frac (14132372105213632619835230977273819835110695542694445528672046046396570819990686713195076500785940392183988687730113711163757077672847409274952868103395247) (((715 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G002082F00AtanSeries.lo = N3.frac (14132372104941165286132044215781781801518003270661101985751001084972755362167457371720077905908081614983062237820964852984030626127839532582669973292640337) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_335c2cafdbf89cd6
  have hBridge52 : q11EdgeS005G002082F00AtanSeries.hi = N3.frac (14132372105213632619835230977273819835110695542694445528672046046396570819990686713195076500785940392183988687730113711163757077672847409274952868103395247) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ee9b0f5c9543dc94
  have hInt53 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt54 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt55 : (14132372104941165286132044215781781801518003270661101985751001084972755362167457371720077905908081614983062237820964852984030626127839532582669973292640337 : Int) * ((715 * 2 ^ 507 : Nat) : Int) = (14132372104941165286132044215781781801518003270661101985751001084972755362167457371720077905908081614983062237820964852984030626127839532582669973292640337 : Int) * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G002082F00AtanDown * q11EdgeS005G002082F00AtanH0) - ((q11EdgeS005G002082F00AtanDown * q11EdgeS005G002082F00AtanP6) / (13 : Rat))) = q11EdgeS005G002082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt58 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt59 : (14132372105213632619835230977273819835110695542694445528672046046396570819990686713195076500785940392183988687730113711163757077672847409274952868103395247 : Int) * ((715 * 2 ^ 507 : Nat) : Int) = (14132372105213632619835230977273819835110695542694445528672046046396570819990686713195076500785940392183988687730113711163757077672847409274952868103395247 : Int) * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G002082F00AtanDown * q11EdgeS005G002082F00AtanH0) + ((q11EdgeS005G002082F00AtanDown * q11EdgeS005G002082F00AtanP6) / (13 : Rat))) + (q11EdgeS005G002082F00AtanUp - q11EdgeS005G002082F00AtanDown)) = q11EdgeS005G002082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_c2e5d1bc962f6230 : q11EdgeS005G002082F00AtanShifted.lo = N3.frac (14594292762130407438867658482098505478716089835689707922616031123930951562233505538953593664581657977616980232603032449943205926255481536180117546811154190045818087943553) (((68187713623046875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G002082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d0f950c4990d4cdc : q11EdgeS005G002082F00AtanShifted.hi = N3.frac (2918858552431278389743494149688261370583311568232893317489284259024579837809798111107276746067973719555680655910079749087498599513417057937757030978781938571683465970611) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G002082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082F00AtanShifted_exact : atanS q11EdgeS005G002082F00AtanReduced = q11EdgeS005G002082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G002082F00AtanReduced q11EdgeS005G002082F00AtanRatio q11EdgeS005G002082F00AtanIndex q11EdgeS005G002082F00AtanSeries q11EdgeS005G002082F00AtanShifted
    q11EdgeS005G002082F00AtanIndex_exact q11EdgeS005G002082F00AtanRatio_exact q11EdgeS005G002082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G002082F00AtanSeries.lo = N3.frac (14132372104941165286132044215781781801518003270661101985751001084972755362167457371720077905908081614983062237820964852984030626127839532582669973292640337) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_335c2cafdbf89cd6
  have hBridge9 : q11EdgeS005G002082F00AtanSeries.hi = N3.frac (14132372105213632619835230977273819835110695542694445528672046046396570819990686713195076500785940392183988687730113711163757077672847409274952868103395247) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ee9b0f5c9543dc94
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt12 : (((68187713623046875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt13 : ((463647609000806116214 : Int) * ((715 * 2 ^ 507 : Nat) : Int) + (14132372104941165286132044215781781801518003270661101985751001084972755362167457371720077905908081614983062237820964852984030626127839532582669973292640337 : Int) * 1000000000000000000000) * (((68187713623046875 * 2 ^ 507 : Nat) : Int) : Int) = (14594292762130407438867658482098505478716089835689707922616031123930951562233505538953593664581657977616980232603032449943205926255481536180117546811154190045818087943553 : Int) * 1000000000000000000000 * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G002082F00AtanSeries.lo) = N3.frac (14594292762130407438867658482098505478716089835689707922616031123930951562233505538953593664581657977616980232603032449943205926255481536180117546811154190045818087943553) (((68187713623046875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt17 : (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt18 : ((463647609000806116215 : Int) * ((715 * 2 ^ 507 : Nat) : Int) + (14132372105213632619835230977273819835110695542694445528672046046396570819990686713195076500785940392183988687730113711163757077672847409274952868103395247 : Int) * 1000000000000000000000) * (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) = (2918858552431278389743494149688261370583311568232893317489284259024579837809798111107276746067973719555680655910079749087498599513417057937757030978781938571683465970611 : Int) * 1000000000000000000000 * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G002082F00AtanSeries.hi) = N3.frac (2918858552431278389743494149688261370583311568232893317489284259024579837809798111107276746067973719555680655910079749087498599513417057937757030978781938571683465970611) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G002082F00AtanShifted.lo = N3.frac (14594292762130407438867658482098505478716089835689707922616031123930951562233505538953593664581657977616980232603032449943205926255481536180117546811154190045818087943553) (((68187713623046875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c2e5d1bc962f6230
  have hBridge21 : q11EdgeS005G002082F00AtanShifted.hi = N3.frac (2918858552431278389743494149688261370583311568232893317489284259024579837809798111107276746067973719555680655910079749087498599513417057937757030978781938571683465970611) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d0f950c4990d4cdc
  have hInt22 : (((68187713623046875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt23 : (((68187713623046875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt24 : (14594292762130407438867658482098505478716089835689707922616031123930951562233505538953593664581657977616980232603032449943205926255481536180117546811154190045818087943553 : Int) * ((68187713623046875 * 2 ^ 507 : Nat) : Int) = (14594292762130407438867658482098505478716089835689707922616031123930951562233505538953593664581657977616980232603032449943205926255481536180117546811154190045818087943553 : Int) * ((68187713623046875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G002082F00AtanSeries.lo) = q11EdgeS005G002082F00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt27 : (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt28 : (2918858552431278389743494149688261370583311568232893317489284259024579837809798111107276746067973719555680655910079749087498599513417057937757030978781938571683465970611 : Int) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) = (2918858552431278389743494149688261370583311568232893317489284259024579837809798111107276746067973719555680655910079749087498599513417057937757030978781938571683465970611 : Int) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G002082F00AtanSeries.hi) = q11EdgeS005G002082F00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G002082F00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_6ef71c0dc9df2424 : q11EdgeS005G002082F00AtanPositive.lo = N3.frac (6056747915536114083739334094617216082033811143019248360759639323670351785060637487156846962583086296986465311506002954289481348193882396197560340974736377456142721301581) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G002082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8c0a6b08706344e0 : q11EdgeS005G002082F00AtanPositive.hi = N3.frac (30283739577706554928689333953091341588877545609806335758779642640552055631981987474839481889442034579870454811753566459541967492649131301560165012323521622028928686871167) (((68187713623046875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G002082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082F00AtanPositive_exact : atanP q11EdgeS005G002082F00AtanMagnitude = q11EdgeS005G002082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G002082F00AtanMagnitude q11EdgeS005G002082F00AtanReduced q11EdgeS005G002082F00AtanShifted q11EdgeS005G002082F00AtanPositive
    q11EdgeS005G002082F00AtanReduced_exact q11EdgeS005G002082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G002082F00AtanMagnitude = N3.frac (323843301332053374743) (181493987212500000000) := by simp only [q11EdgeS005G002082F00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (181493987212500000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 181493987212500000000 < (323843301332053374743 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G002082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G002082F00AtanShifted.lo = N3.frac (14594292762130407438867658482098505478716089835689707922616031123930951562233505538953593664581657977616980232603032449943205926255481536180117546811154190045818087943553) (((68187713623046875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c2e5d1bc962f6230
  have hBridge24 : q11EdgeS005G002082F00AtanShifted.hi = N3.frac (2918858552431278389743494149688261370583311568232893317489284259024579837809798111107276746067973719555680655910079749087498599513417057937757030978781938571683465970611) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d0f950c4990d4cdc
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt32 : (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt33 : ((157079632679489661923 : Int) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) - (2918858552431278389743494149688261370583311568232893317489284259024579837809798111107276746067973719555680655910079749087498599513417057937757030978781938571683465970611 : Int) * 100000000000000000000) * (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) = (6056747915536114083739334094617216082033811143019248360759639323670351785060637487156846962583086296986465311506002954289481348193882396197560340974736377456142721301581 : Int) * 100000000000000000000 * ((13637542724609375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G002082F00AtanShifted.hi) = N3.frac (6056747915536114083739334094617216082033811143019248360759639323670351785060637487156846962583086296986465311506002954289481348193882396197560340974736377456142721301581) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((68187713623046875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt42 : (((68187713623046875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt43 : ((314159265358979323847 : Int) * ((68187713623046875 * 2 ^ 507 : Nat) : Int) - (14594292762130407438867658482098505478716089835689707922616031123930951562233505538953593664581657977616980232603032449943205926255481536180117546811154190045818087943553 : Int) * 200000000000000000000) * (((68187713623046875 * 2 ^ 507 : Nat) : Int) : Int) = (30283739577706554928689333953091341588877545609806335758779642640552055631981987474839481889442034579870454811753566459541967492649131301560165012323521622028928686871167 : Int) * 200000000000000000000 * ((68187713623046875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G002082F00AtanShifted.lo) = N3.frac (30283739577706554928689333953091341588877545609806335758779642640552055631981987474839481889442034579870454811753566459541967492649131301560165012323521622028928686871167) (((68187713623046875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G002082F00AtanPositive.lo = N3.frac (6056747915536114083739334094617216082033811143019248360759639323670351785060637487156846962583086296986465311506002954289481348193882396197560340974736377456142721301581) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6ef71c0dc9df2424
  have hBridge46 : q11EdgeS005G002082F00AtanPositive.hi = N3.frac (30283739577706554928689333953091341588877545609806335758779642640552055631981987474839481889442034579870454811753566459541967492649131301560165012323521622028928686871167) (((68187713623046875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8c0a6b08706344e0
  have hInt47 : (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt48 : (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt49 : (6056747915536114083739334094617216082033811143019248360759639323670351785060637487156846962583086296986465311506002954289481348193882396197560340974736377456142721301581 : Int) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) = (6056747915536114083739334094617216082033811143019248360759639323670351785060637487156846962583086296986465311506002954289481348193882396197560340974736377456142721301581 : Int) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G002082F00AtanShifted.hi) = q11EdgeS005G002082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((68187713623046875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt52 : (((68187713623046875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt53 : (30283739577706554928689333953091341588877545609806335758779642640552055631981987474839481889442034579870454811753566459541967492649131301560165012323521622028928686871167 : Int) * ((68187713623046875 * 2 ^ 507 : Nat) : Int) = (30283739577706554928689333953091341588877545609806335758779642640552055631981987474839481889442034579870454811753566459541967492649131301560165012323521622028928686871167 : Int) * ((68187713623046875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G002082F00AtanShifted.lo) = q11EdgeS005G002082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G002082F00AtanValue_exact : atanI q11EdgeS005G002082F00AtanArgument = q11EdgeS005G002082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G002082F00AtanArgument q11EdgeS005G002082F00AtanMagnitude q11EdgeS005G002082F00AtanPositive q11EdgeS005G002082F00AtanValue
    q11EdgeS005G002082F00AtanMagnitude_exact q11EdgeS005G002082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G002082F00AtanArgument = N3.frac (323843301332053374743) (181493987212500000000) := by simp only [q11EdgeS005G002082F00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (181493987212500000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 181493987212500000000 ≤ (323843301332053374743 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G002082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G002082F00AtanPositive.lo = N3.frac (6056747915536114083739334094617216082033811143019248360759639323670351785060637487156846962583086296986465311506002954289481348193882396197560340974736377456142721301581) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6ef71c0dc9df2424
  have hBridge10 : q11EdgeS005G002082F00AtanPositive.hi = N3.frac (30283739577706554928689333953091341588877545609806335758779642640552055631981987474839481889442034579870454811753566459541967492649131301560165012323521622028928686871167) (((68187713623046875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8c0a6b08706344e0
  have hInt11 : 0 < ((13637542724609375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt12 : (1165454704391 : Int) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) ≤ (6056747915536114083739334094617216082033811143019248360759639323670351785060637487156846962583086296986465311506002954289481348193882396197560340974736377456142721301581 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4900879253221998973869029399760415591404258637384308613571921041274584081915454892769418962898998929734279308500271713720298043473373398535131970878633548475634712313856 rfl
  have hInt13 : (6056747915536114083739334094617216082033811143019248360759639323670351785060637487156846962583086296986465311506002954289481348193882396197560340974736377456142721301581 : Int) * 1099511627776 < ((1165454704391 : Int)+1) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 813169293276393206451846169652996014637975402949654580960679857623696348820244098298789328148416774276667906224350968827529931209995878889501567271766451524365287686143 rfl
  have hBridge14 : (rdn q11EdgeS005G002082F00AtanPositive.lo) = N3.frac (1165454704391) 1099511627776 := root129_rdn_cert (1165454704391 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((68187713623046875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 68187713623046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt16 : ((1165454704393 : Int)-1) * ((68187713623046875 * 2 ^ 507 : Nat) : Int) < (30283739577706554928689333953091341588877545609806335758779642640552055631981987474839481889442034579870454811753566459541967492649131301560165012323521622028928686871167 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 24504424412613194686114316797527177450352379044799106842925065782460959987945865814136662442558778936611124041801377046952666713265964778980926386975200263139028570734591 rfl
  have hInt17 : (30283739577706554928689333953091341588877545609806335758779642640552055631981987474839481889442034579870454811753566459541967492649131301560165012323521622028928686871167 : Int) * 1099511627776 ≤ (1165454704393 : Int) * ((68187713623046875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4065818319878766215490061049539880579858791156870709129737938712030442165732629141204379012678299583443612031821736365786473160150881608142241303776799736860971429265408 rfl
  have hBridge18 : (rup q11EdgeS005G002082F00AtanPositive.hi) = N3.frac (1165454704393) 1099511627776 := root129_rup_cert (1165454704393 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G002082F00AtanValue.lo = N3.frac (1165454704391) (1099511627776) := by simp only [q11EdgeS005G002082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G002082F00AtanValue.hi = N3.frac (1165454704393) (1099511627776) := by simp only [q11EdgeS005G002082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1165454704391 : Int) * 1099511627776 = (1165454704391 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G002082F00AtanPositive.lo) = q11EdgeS005G002082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1165454704393 : Int) * 1099511627776 = (1165454704393 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G002082F00AtanPositive.hi) = q11EdgeS005G002082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G002082F00 : EV := ⟨⟨((883675555617 : Rat) / 1099511627776), ((441837777813 : Rat) / 549755813888)⟩, ⟨((1790264234829 : Rat) / 2199023255552), ((1790264234835 : Rat) / 2199023255552)⟩, ⟨((1165454704391 : Rat) / 1099511627776), ((1165454704393 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G002082F00AtU_exact : edge q11EdgeS005G002082F00U q11EdgeS005G002082Y = q11EdgeS005G002082F00 := by
  refine q11Edge082_exact q11EdgeS005G002082F00U q11EdgeS005G002082Y q11EdgeS005G002082F00LogArgument q11EdgeS005G002082F00AtanArgument q11EdgeS005G002082F00LogValue q11EdgeS005G002082F00AtanValue q11EdgeS005G002082F00
    q11EdgeS005G002082F00LogArgument_exact q11EdgeS005G002082F00AtanArgument_exact q11EdgeS005G002082F00LogValue_exact q11EdgeS005G002082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G002082F00U = N3.frac (971529903996160124229) (493403098902687605000) := by simp only [q11EdgeS005G002082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 493403098902687605000 ≤ (971529903996160124229 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G002082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (98680619780537521 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 98680619780537521 ≤ (108896392327500000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G002082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G002082F00LogValue.lo = N3.frac (1790264234829) (1099511627776) := by simp only [q11EdgeS005G002082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G002082F00LogValue.hi = N3.frac (1790264234835) (1099511627776) := by simp only [q11EdgeS005G002082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (1790264234829 : Int) * (2199023255552 : Int) = (1790264234829 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082F00LogValue.lo) = N3.frac (1790264234829) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (1790264234835 : Int) * (2199023255552 : Int) = (1790264234835 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082F00LogValue.hi) = N3.frac (1790264234835) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G002082F00AtanValue.lo = N3.frac (1165454704391) (1099511627776) := by simp only [q11EdgeS005G002082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G002082F00AtanValue.hi = N3.frac (1165454704393) (1099511627776) := by simp only [q11EdgeS005G002082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((1790264234829 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-408759020723 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082F00LogValue.lo) - (1 : Rat)) = N3.frac (-408759020723) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (493403098902687605000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1085004888848433535989537832960000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (971529903996160124229 : Int) * (-408759020723 : Int) * (1085004888848433535989537832960000 : Int) = (-397121612160580616732148065397567 : Int) * 493403098902687605000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G002082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082F00LogValue.lo) - (1 : Rat))) = N3.frac (-397121612160580616732148065397567) (1085004888848433535989537832960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (98680619780537521 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (3390640277651354799967305728 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (108896392327500000 : Int) * (1165454704391 : Int) * (3390640277651354799967305728 : Int) = (3966056647790402280001640625 : Int) * 98680619780537521 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G002082Y * q11EdgeS005G002082F00AtanValue.lo) = N3.frac (3966056647790402280001640625) (3390640277651354799967305728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1085004888848433535989537832960000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (3390640277651354799967305728 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (1085004888848433535989537832960000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-397121612160580616732148065397567 : Int) * 3390640277651354799967305728 + (3966056647790402280001640625 : Int) * 1085004888848433535989537832960000) * (1085004888848433535989537832960000 : Int) = (872016515132348112868376934602433 : Int) * 1085004888848433535989537832960000 * 3390640277651354799967305728 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G002082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G002082Y * q11EdgeS005G002082F00AtanValue.lo)) = N3.frac (872016515132348112868376934602433) (1085004888848433535989537832960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((1790264234835 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-408759020717 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082F00LogValue.hi) - (1 : Rat)) = N3.frac (-408759020717) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (493403098902687605000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (1085004888848433535989537832960000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (971529903996160124229 : Int) * (-408759020717 : Int) * (1085004888848433535989537832960000 : Int) = (-397121612154751437308171104652193 : Int) * 493403098902687605000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G002082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082F00LogValue.hi) - (1 : Rat))) = N3.frac (-397121612154751437308171104652193) (1085004888848433535989537832960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (98680619780537521 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (3390640277651354799967305728 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (108896392327500000 : Int) * (1165454704393 : Int) * (3390640277651354799967305728 : Int) = (3966056647797208304522109375 : Int) * 98680619780537521 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G002082Y * q11EdgeS005G002082F00AtanValue.hi) = N3.frac (3966056647797208304522109375) (3390640277651354799967305728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1085004888848433535989537832960000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (3390640277651354799967305728 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1085004888848433535989537832960000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-397121612154751437308171104652193 : Int) * 3390640277651354799967305728 + (3966056647797208304522109375 : Int) * 1085004888848433535989537832960000) * (1085004888848433535989537832960000 : Int) = (872016515140355220138903895347807 : Int) * 1085004888848433535989537832960000 * 3390640277651354799967305728 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G002082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G002082Y * q11EdgeS005G002082F00AtanValue.hi)) = N3.frac (872016515140355220138903895347807) (1085004888848433535989537832960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1085004888848433535989537832960000 : Nat) := by decide +kernel
  have hInt79 : (883675555617 : Int) * 1085004888848433535989537832960000 ≤ (872016515132348112868376934602433 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (872016515132348112868376934602433 : Int) * 1099511627776 < ((883675555617 : Int)+1) * 1085004888848433535989537832960000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G002082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G002082Y * q11EdgeS005G002082F00AtanValue.lo))) = N3.frac (883675555617) 1099511627776 := root129_rdn_cert (883675555617 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1085004888848433535989537832960000 : Nat) := by decide +kernel
  have hInt83 : ((883675555626 : Int)-1) * 1085004888848433535989537832960000 < (872016515140355220138903895347807 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (872016515140355220138903895347807 : Int) * 1099511627776 ≤ (883675555626 : Int) * 1085004888848433535989537832960000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G002082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G002082Y * q11EdgeS005G002082F00AtanValue.hi))) = N3.frac (883675555626) 1099511627776 := root129_rup_cert (883675555626 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G002082F00.g.lo = N3.frac (883675555617) (1099511627776) := by simp only [q11EdgeS005G002082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (883675555617 : Int) * 1099511627776 = (883675555617 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G002082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G002082Y * q11EdgeS005G002082F00AtanValue.lo))) = q11EdgeS005G002082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G002082F00.g.hi = N3.frac (441837777813) (549755813888) := by simp only [q11EdgeS005G002082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (883675555626 : Int) * 549755813888 = (441837777813 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G002082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G002082Y * q11EdgeS005G002082F00AtanValue.hi))) = q11EdgeS005G002082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G002082F00.l.lo = N3.frac (1790264234829) (2199023255552) := by simp only [q11EdgeS005G002082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1790264234829 : Int) * 2199023255552 = (1790264234829 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082F00LogValue.lo) = q11EdgeS005G002082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G002082F00.l.hi = N3.frac (1790264234835) (2199023255552) := by simp only [q11EdgeS005G002082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1790264234835 : Int) * 2199023255552 = (1790264234835 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082F00LogValue.hi) = q11EdgeS005G002082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G002082F00.a.lo = N3.frac (1165454704391) (1099511627776) := by simp only [q11EdgeS005G002082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1165454704391 : Int) * 1099511627776 = (1165454704391 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G002082F00AtanValue.lo = q11EdgeS005G002082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G002082F00.a.hi = N3.frac (1165454704393) (1099511627776) := by simp only [q11EdgeS005G002082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (1165454704393 : Int) * 1099511627776 = (1165454704393 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G002082F00AtanValue.hi = q11EdgeS005G002082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G002082F00_exact : edge (q11EdgeS005G002082X + frequencyEdge 0) q11EdgeS005G002082Y = q11EdgeS005G002082F00 := by
  rw [q11EdgeS005G002082F00U_exact]
  exact q11EdgeS005G002082F00AtU_exact

end Li2Lean.P0.Q11Data
end
