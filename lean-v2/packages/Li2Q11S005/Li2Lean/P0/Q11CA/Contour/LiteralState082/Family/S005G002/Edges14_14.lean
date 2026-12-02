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

def q11EdgeS005G002082E0U : Rat := ((724828354544816321729 : Rat) / 493403098902687605000)
def q11EdgeS005G002082E0LogArgument : Rat := ((821836750100765973400562082554317237549441 : Rat) / 243446618006775326481245492220636025000000)
def q11EdgeS005G002082E0AtanArgument : Rat := ((724828354544816321729 : Rat) / 544481961637500000000)
theorem q11EdgeS005G002082E0U_exact : q11EdgeS005G002082X = q11EdgeS005G002082E0U := by
  have hBridge1 : q11EdgeS005G002082X = N3.frac (724828354544816321729) (493403098902687605000) := by simp only [q11EdgeS005G002082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G002082E0U = N3.frac (724828354544816321729) (493403098902687605000) := by simp only [q11EdgeS005G002082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (493403098902687605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (493403098902687605000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (724828354544816321729 : Int) * 493403098902687605000 = (724828354544816321729 : Int) * 493403098902687605000 := by decide +kernel
  have hBridge6 : q11EdgeS005G002082X = q11EdgeS005G002082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS005G002082E0LogArgument_exact : q11EdgeS005G002082E0U ^ 2 + q11EdgeS005G002082Y ^ 2 = q11EdgeS005G002082E0LogArgument := by
  have hBridge1 : q11EdgeS005G002082E0U = N3.frac (724828354544816321729) (493403098902687605000) := by simp only [q11EdgeS005G002082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (493403098902687605000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (493403098902687605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (243446618006775326481245492220636025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (724828354544816321729 : Int) * (724828354544816321729 : Int) * (243446618006775326481245492220636025000000 : Int) = (525376143552145951719155832554317237549441 : Int) * 493403098902687605000 * 493403098902687605000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G002082E0U * q11EdgeS005G002082E0U) = N3.frac (525376143552145951719155832554317237549441) (243446618006775326481245492220636025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082E0U ^ 2) = (q11EdgeS005G002082E0U * q11EdgeS005G002082E0U) := pow_two q11EdgeS005G002082E0U
  have hBridge8 : (q11EdgeS005G002082E0U ^ 2) = N3.frac (525376143552145951719155832554317237549441) (243446618006775326481245492220636025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((525376143552145951719155832554317237549441 : Int) * 9737864720271013059249819688825441 + (11858424261944800867256250000000000 : Int) * 243446618006775326481245492220636025000000) * (243446618006775326481245492220636025000000 : Int) = (821836750100765973400562082554317237549441 : Int) * 243446618006775326481245492220636025000000 * 9737864720271013059249819688825441 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G002082E0U ^ 2) + (q11EdgeS005G002082Y ^ 2)) = N3.frac (821836750100765973400562082554317237549441) (243446618006775326481245492220636025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G002082E0LogArgument = N3.frac (821836750100765973400562082554317237549441) (243446618006775326481245492220636025000000) := by simp only [q11EdgeS005G002082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (243446618006775326481245492220636025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (243446618006775326481245492220636025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (821836750100765973400562082554317237549441 : Int) * 243446618006775326481245492220636025000000 = (821836750100765973400562082554317237549441 : Int) * 243446618006775326481245492220636025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G002082E0U ^ 2) + (q11EdgeS005G002082Y ^ 2)) = q11EdgeS005G002082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G002082E0AtanArgument_exact : q11EdgeS005G002082E0U / q11EdgeS005G002082Y = q11EdgeS005G002082E0AtanArgument := by
  have hBridge1 : q11EdgeS005G002082E0U = N3.frac (724828354544816321729) (493403098902687605000) := by simp only [q11EdgeS005G002082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G002082Y = N3.frac (108896392327500000) (98680619780537521) := by simp only [q11EdgeS005G002082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (493403098902687605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (98680619780537521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (544481961637500000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (108896392327500000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (724828354544816321729 : Int) * 98680619780537521 * (544481961637500000000 : Int) = (724828354544816321729 : Int) * 493403098902687605000 * (108896392327500000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G002082E0U / q11EdgeS005G002082Y) = N3.frac (724828354544816321729) (544481961637500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G002082E0AtanArgument = N3.frac (724828354544816321729) (544481961637500000000) := by simp only [q11EdgeS005G002082E0AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (544481961637500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (544481961637500000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (724828354544816321729 : Int) * 544481961637500000000 = (724828354544816321729 : Int) * 544481961637500000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G002082E0U / q11EdgeS005G002082Y) = q11EdgeS005G002082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G002082E0LogK : Int := 2
def q11EdgeS005G002082E0LogDown : Rat := ((463971871055 : Rat) / 549755813888)
def q11EdgeS005G002082E0LogUp : Rat := ((927943742111 : Rat) / 1099511627776)
def q11EdgeS005G002082E0LogY : Rat := ((-85783942833 : Rat) / 1013727684943)
theorem q11EdgeS005G002082E0LogK_exact : logRed q11EdgeS005G002082E0LogArgument = q11EdgeS005G002082E0LogK := by
  have hBridge1 : q11EdgeS005G002082E0LogArgument = N3.frac (821836750100765973400562082554317237549441) (243446618006775326481245492220636025000000) := by simp only [q11EdgeS005G002082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (243446618006775326481245492220636025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-59126769952860162573312818480315069059839 : Int) * 821836750100765973400562082554317237549441 + (199602495445888033116717587925906684490726 : Int) * 243446618006775326481245492220636025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G002082E0LogArgument.num = (821836750100765973400562082554317237549441 : Int) ∧ q11EdgeS005G002082E0LogArgument.den = (243446618006775326481245492220636025000000 : Nat) := N3.canonical hInt2 (-59126769952860162573312818480315069059839) (199602495445888033116717587925906684490726) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 821836750100765973400562082554317237549441 := by decide +kernel
  have hInt6 : (821836750100765973400562082554317237549441 : Nat) < 2 ^ (139 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 821836750100765973400562082554317237549441 = 139 := N3.log2 hInt5 hInt6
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
  have hInt21 : (821836750100765973400562082554317237549441 : Int) * 1 * (973786472027101305924981968882544100000000 : Int) = (821836750100765973400562082554317237549441 : Int) * 243446618006775326481245492220636025000000 * (4 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G002082E0LogArgument / pow2z (2 : Int)) = N3.frac (821836750100765973400562082554317237549441) (973786472027101305924981968882544100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (821836750100765973400562082554317237549441 : Int) * 3 ≤ (4 : Int) * 973786472027101305924981968882544100000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G002082E0LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (973786472027101305924981968882544100000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 973786472027101305924981968882544100000000 ≤ (821836750100765973400562082554317237549441 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G002082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (139 : Int) - 137 = 2 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G002082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G002082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 821836750100765973400562082554317237549441 : Int) - (Nat.log2 243446618006775326481245492220636025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G002082E0LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS005G002082E0LogDown_exact : rdn (q11EdgeS005G002082E0LogArgument / pow2z q11EdgeS005G002082E0LogK) = q11EdgeS005G002082E0LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G002082E0LogK = pow2z (2 : Int) := by simp only [q11EdgeS005G002082E0LogK]
  have hBridge8 : pow2z q11EdgeS005G002082E0LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082E0LogArgument = N3.frac (821836750100765973400562082554317237549441) (243446618006775326481245492220636025000000) := by simp only [q11EdgeS005G002082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (243446618006775326481245492220636025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (973786472027101305924981968882544100000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (821836750100765973400562082554317237549441 : Int) * 1 * (973786472027101305924981968882544100000000 : Int) = (821836750100765973400562082554317237549441 : Int) * 243446618006775326481245492220636025000000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G002082E0LogArgument / pow2z q11EdgeS005G002082E0LogK) = N3.frac (821836750100765973400562082554317237549441) (973786472027101305924981968882544100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (973786472027101305924981968882544100000000 : Nat) := by decide +kernel
  have hInt17 : (927943742110 : Int) * 973786472027101305924981968882544100000000 ≤ (821836750100765973400562082554317237549441 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (821836750100765973400562082554317237549441 : Int) * 1099511627776 < ((927943742110 : Int)+1) * 973786472027101305924981968882544100000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G002082E0LogArgument / pow2z q11EdgeS005G002082E0LogK)) = N3.frac (927943742110) 1099511627776 := root129_rdn_cert (927943742110 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G002082E0LogDown = N3.frac (463971871055) (549755813888) := by simp only [q11EdgeS005G002082E0LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (927943742110 : Int) * 549755813888 = (463971871055 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G002082E0LogArgument / pow2z q11EdgeS005G002082E0LogK)) = q11EdgeS005G002082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G002082E0LogUp_exact : rup (q11EdgeS005G002082E0LogArgument / pow2z q11EdgeS005G002082E0LogK) = q11EdgeS005G002082E0LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G002082E0LogK = pow2z (2 : Int) := by simp only [q11EdgeS005G002082E0LogK]
  have hBridge8 : pow2z q11EdgeS005G002082E0LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082E0LogArgument = N3.frac (821836750100765973400562082554317237549441) (243446618006775326481245492220636025000000) := by simp only [q11EdgeS005G002082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (243446618006775326481245492220636025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (973786472027101305924981968882544100000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (821836750100765973400562082554317237549441 : Int) * 1 * (973786472027101305924981968882544100000000 : Int) = (821836750100765973400562082554317237549441 : Int) * 243446618006775326481245492220636025000000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G002082E0LogArgument / pow2z q11EdgeS005G002082E0LogK) = N3.frac (821836750100765973400562082554317237549441) (973786472027101305924981968882544100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (973786472027101305924981968882544100000000 : Nat) := by decide +kernel
  have hInt17 : ((927943742111 : Int)-1) * 973786472027101305924981968882544100000000 < (821836750100765973400562082554317237549441 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (821836750100765973400562082554317237549441 : Int) * 1099511627776 ≤ (927943742111 : Int) * 973786472027101305924981968882544100000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G002082E0LogArgument / pow2z q11EdgeS005G002082E0LogK)) = N3.frac (927943742111) 1099511627776 := root129_rup_cert (927943742111 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G002082E0LogUp = N3.frac (927943742111) (1099511627776) := by simp only [q11EdgeS005G002082E0LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (927943742111 : Int) * 1099511627776 = (927943742111 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G002082E0LogArgument / pow2z q11EdgeS005G002082E0LogK)) = q11EdgeS005G002082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G002082E0LogY_exact : logCoordinate q11EdgeS005G002082E0LogDown = q11EdgeS005G002082E0LogY := by
  have hBridge1 : q11EdgeS005G002082E0LogDown = N3.frac (463971871055) (549755813888) := by simp only [q11EdgeS005G002082E0LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((463971871055 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-85783942833 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G002082E0LogDown - (1 : Rat)) = N3.frac (-85783942833) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((463971871055 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1013727684943 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G002082E0LogDown + (1 : Rat)) = N3.frac (1013727684943) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1013727684943 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1013727684943 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-85783942833 : Int) * 549755813888 * (1013727684943 : Int) = (-85783942833 : Int) * 549755813888 * (1013727684943 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G002082E0LogDown - (1 : Rat)) / (q11EdgeS005G002082E0LogDown + (1 : Rat))) = N3.frac (-85783942833) (1013727684943) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G002082E0LogDown = ((q11EdgeS005G002082E0LogDown - (1 : Rat)) / (q11EdgeS005G002082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G002082E0LogDown = N3.frac (-85783942833) (1013727684943) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G002082E0LogY = N3.frac (-85783942833) (1013727684943) := by simp only [q11EdgeS005G002082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1013727684943 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1013727684943 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-85783942833 : Int) * 1013727684943 = (-85783942833 : Int) * 1013727684943 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G002082E0LogDown = q11EdgeS005G002082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G002082E0LogH0 : Rat := ((442296684398440445911410830712222561784247161259986371634077045697132623683638139634026632945537498396656999013420377329548 : Rat) / 441238908978911466787536168383119531085841498269400848169440439405698807679824147466598026868129670386767251207889554880865)
def q11EdgeS005G002082E0LogH1 : Rat := ((431223796015776475417884974030941768332102961319717333330504652802052255191295295923081518323601441 : Rat) / 1288108488738437812713122239513412468043809459094553507493735616183652654235535893089733275550161155)
def q11EdgeS005G002082E0LogH2 : Rat := ((83993694150579337030947261038281463616497362344243423848475172763110019168 : Rat) / 417819373031493757274755098001840103695961712340951115423814486328023240865)
def q11EdgeS005G002082E0LogH3 : Rat := ((11681648868274877347547981088499115982826840604791 : Rat) / 81315990076925506488185742728490078447156555672077)
def q11EdgeS005G002082E0LogH4 : Rat := ((11370311975050615666638740 : Rat) / 101736738102769532622411651)
def q11EdgeS005G002082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G002082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G002082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G002082E0LogP1 : Rat := ((7358884847975412065889 : Rat) / 1027643819219894268913249)
def q11EdgeS005G002082E0LogP2 : Rat := ((54153186205762103552454484066247846877360321 : Rat) / 1056051819180850733612801853616754265547487736001)
def q11EdgeS005G002082E0LogP3 : Rat := ((398507061439173839150436283314080198711883579025300055329646190369 : Rat) / 1085245124757126642272091163641143126483017434651821079022894769683177249)
def q11EdgeS005G002082E0LogP4 : Rat := ((2932567576235942973192700122678114159806678854584793605305118056144907633998264865223041 : Rat) / 1115245444795184253431274666245378760211090440774505201293277589769396237433364409601500671472001)
def q11EdgeS005G002082E0LogP5 : Rat := ((21580427102426659840079286781768899921893028544382970249112857824786197697373793587407668315388337572572948449 : Rat) / 1146075088256912900746847190605505275547640255245197008232312829625191708259283499913241628228908234770824029111401441249)
def q11EdgeS005G002082E0LogP6 : Rat := ((158807878016885473008727861256648160972440984284782876443191864177161728870337745211008607210655628530881259904418951414794988356161 : Rat) / 1177756980809111370125799185688284429768635857648282775390311067542183671871295642444251197296916192939230111515532467661709074070552115551208001)
theorem q11EdgeS005G002082E0LogH6_exact : hsum (q11EdgeS005G002082E0LogY ^ 2) 6 0 = q11EdgeS005G002082E0LogH6 := by
  have hBridge1 : q11EdgeS005G002082E0LogY = N3.frac (-85783942833) (1013727684943) := by simp only [q11EdgeS005G002082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1013727684943 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1013727684943 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1027643819219894268913249 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-85783942833 : Int) * (-85783942833 : Int) * (1027643819219894268913249 : Int) = (7358884847975412065889 : Int) * 1013727684943 * 1013727684943 := by decide +kernel
  have hBridge6 : (q11EdgeS005G002082E0LogY * q11EdgeS005G002082E0LogY) = N3.frac (7358884847975412065889) (1027643819219894268913249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082E0LogY ^ 2) = (q11EdgeS005G002082E0LogY * q11EdgeS005G002082E0LogY) := pow_two q11EdgeS005G002082E0LogY
  have hBridge8 : (q11EdgeS005G002082E0LogY ^ 2) = N3.frac (7358884847975412065889) (1027643819219894268913249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082E0LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G002082E0LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G002082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G002082E0LogH5_exact : hsum (q11EdgeS005G002082E0LogY ^ 2) 5 1 = q11EdgeS005G002082E0LogH5 := by
  have hBridge1 : q11EdgeS005G002082E0LogY = N3.frac (-85783942833) (1013727684943) := by simp only [q11EdgeS005G002082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1013727684943 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1013727684943 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1027643819219894268913249 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-85783942833 : Int) * (-85783942833 : Int) * (1027643819219894268913249 : Int) = (7358884847975412065889 : Int) * 1013727684943 * 1013727684943 := by decide +kernel
  have hBridge6 : (q11EdgeS005G002082E0LogY * q11EdgeS005G002082E0LogY) = N3.frac (7358884847975412065889) (1027643819219894268913249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082E0LogY ^ 2) = (q11EdgeS005G002082E0LogY * q11EdgeS005G002082E0LogY) := pow_two q11EdgeS005G002082E0LogY
  have hBridge8 : (q11EdgeS005G002082E0LogY ^ 2) = N3.frac (7358884847975412065889) (1027643819219894268913249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082E0LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G002082E0LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G002082E0LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G002082E0LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1027643819219894268913249 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7358884847975412065889 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1027643819219894268913249 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G002082E0LogY ^ 2) * q11EdgeS005G002082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G002082E0LogY ^ 2) * q11EdgeS005G002082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G002082E0LogY ^ 2) * q11EdgeS005G002082E0LogH6)) = q11EdgeS005G002082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G002082E0LogY ^ 2) 5 0 q11EdgeS005G002082E0LogH6 q11EdgeS005G002082E0LogH5 q11EdgeS005G002082E0LogH6_exact hBridge32
theorem q11EdgeS005G002082E0LogH4_exact : hsum (q11EdgeS005G002082E0LogY ^ 2) 4 2 = q11EdgeS005G002082E0LogH4 := by
  have hBridge1 : q11EdgeS005G002082E0LogY = N3.frac (-85783942833) (1013727684943) := by simp only [q11EdgeS005G002082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1013727684943 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1013727684943 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1027643819219894268913249 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-85783942833 : Int) * (-85783942833 : Int) * (1027643819219894268913249 : Int) = (7358884847975412065889 : Int) * 1013727684943 * 1013727684943 := by decide +kernel
  have hBridge6 : (q11EdgeS005G002082E0LogY * q11EdgeS005G002082E0LogY) = N3.frac (7358884847975412065889) (1027643819219894268913249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082E0LogY ^ 2) = (q11EdgeS005G002082E0LogY * q11EdgeS005G002082E0LogY) := pow_two q11EdgeS005G002082E0LogY
  have hBridge8 : (q11EdgeS005G002082E0LogY ^ 2) = N3.frac (7358884847975412065889) (1027643819219894268913249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082E0LogH4 = N3.frac (11370311975050615666638740) (101736738102769532622411651) := by simp only [q11EdgeS005G002082E0LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G002082E0LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G002082E0LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1027643819219894268913249 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (11304082011418836958045739 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7358884847975412065889 : Int) * (1 : Int) * (11304082011418836958045739 : Int) = (7358884847975412065889 : Int) * 1027643819219894268913249 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G002082E0LogY ^ 2) * q11EdgeS005G002082E0LogH5) = N3.frac (7358884847975412065889) (11304082011418836958045739) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (11304082011418836958045739 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (101736738102769532622411651 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 11304082011418836958045739 + (7358884847975412065889 : Int) * 9) * (101736738102769532622411651 : Int) = (11370311975050615666638740 : Int) * 9 * 11304082011418836958045739 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G002082E0LogY ^ 2) * q11EdgeS005G002082E0LogH5)) = N3.frac (11370311975050615666638740) (101736738102769532622411651) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (101736738102769532622411651 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (101736738102769532622411651 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11370311975050615666638740 : Int) * 101736738102769532622411651 = (11370311975050615666638740 : Int) * 101736738102769532622411651 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G002082E0LogY ^ 2) * q11EdgeS005G002082E0LogH5)) = q11EdgeS005G002082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G002082E0LogY ^ 2) 4 1 q11EdgeS005G002082E0LogH5 q11EdgeS005G002082E0LogH4 q11EdgeS005G002082E0LogH5_exact hBridge32
theorem q11EdgeS005G002082E0LogH3_exact : hsum (q11EdgeS005G002082E0LogY ^ 2) 3 3 = q11EdgeS005G002082E0LogH3 := by
  have hBridge1 : q11EdgeS005G002082E0LogY = N3.frac (-85783942833) (1013727684943) := by simp only [q11EdgeS005G002082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1013727684943 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1013727684943 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1027643819219894268913249 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-85783942833 : Int) * (-85783942833 : Int) * (1027643819219894268913249 : Int) = (7358884847975412065889 : Int) * 1013727684943 * 1013727684943 := by decide +kernel
  have hBridge6 : (q11EdgeS005G002082E0LogY * q11EdgeS005G002082E0LogY) = N3.frac (7358884847975412065889) (1027643819219894268913249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082E0LogY ^ 2) = (q11EdgeS005G002082E0LogY * q11EdgeS005G002082E0LogY) := pow_two q11EdgeS005G002082E0LogY
  have hBridge8 : (q11EdgeS005G002082E0LogY ^ 2) = N3.frac (7358884847975412065889) (1027643819219894268913249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082E0LogH3 = N3.frac (11681648868274877347547981088499115982826840604791) (81315990076925506488185742728490078447156555672077) := by simp only [q11EdgeS005G002082E0LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G002082E0LogH4 = N3.frac (11370311975050615666638740) (101736738102769532622411651) := by simp only [q11EdgeS005G002082E0LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1027643819219894268913249 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (101736738102769532622411651 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (11616570010989358069740820389784296921022365096011 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7358884847975412065889 : Int) * (11370311975050615666638740 : Int) * (11616570010989358069740820389784296921022365096011 : Int) = (9296979612217039686737242673545580257782215540 : Int) * 1027643819219894268913249 * 101736738102769532622411651 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G002082E0LogY ^ 2) * q11EdgeS005G002082E0LogH4) = N3.frac (9296979612217039686737242673545580257782215540) (11616570010989358069740820389784296921022365096011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (11616570010989358069740820389784296921022365096011 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (81315990076925506488185742728490078447156555672077 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 11616570010989358069740820389784296921022365096011 + (9296979612217039686737242673545580257782215540 : Int) * 7) * (81315990076925506488185742728490078447156555672077 : Int) = (11681648868274877347547981088499115982826840604791 : Int) * 7 * 11616570010989358069740820389784296921022365096011 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G002082E0LogY ^ 2) * q11EdgeS005G002082E0LogH4)) = N3.frac (11681648868274877347547981088499115982826840604791) (81315990076925506488185742728490078447156555672077) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (81315990076925506488185742728490078447156555672077 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (81315990076925506488185742728490078447156555672077 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11681648868274877347547981088499115982826840604791 : Int) * 81315990076925506488185742728490078447156555672077 = (11681648868274877347547981088499115982826840604791 : Int) * 81315990076925506488185742728490078447156555672077 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G002082E0LogY ^ 2) * q11EdgeS005G002082E0LogH4)) = q11EdgeS005G002082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G002082E0LogY ^ 2) 3 2 q11EdgeS005G002082E0LogH4 q11EdgeS005G002082E0LogH3 q11EdgeS005G002082E0LogH4_exact hBridge32
theorem q11EdgeS005G002082E0LogH2_exact : hsum (q11EdgeS005G002082E0LogY ^ 2) 2 4 = q11EdgeS005G002082E0LogH2 := by
  have hBridge1 : q11EdgeS005G002082E0LogY = N3.frac (-85783942833) (1013727684943) := by simp only [q11EdgeS005G002082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1013727684943 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1013727684943 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1027643819219894268913249 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-85783942833 : Int) * (-85783942833 : Int) * (1027643819219894268913249 : Int) = (7358884847975412065889 : Int) * 1013727684943 * 1013727684943 := by decide +kernel
  have hBridge6 : (q11EdgeS005G002082E0LogY * q11EdgeS005G002082E0LogY) = N3.frac (7358884847975412065889) (1027643819219894268913249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082E0LogY ^ 2) = (q11EdgeS005G002082E0LogY * q11EdgeS005G002082E0LogY) := pow_two q11EdgeS005G002082E0LogY
  have hBridge8 : (q11EdgeS005G002082E0LogY ^ 2) = N3.frac (7358884847975412065889) (1027643819219894268913249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082E0LogH2 = N3.frac (83993694150579337030947261038281463616497362344243423848475172763110019168) (417819373031493757274755098001840103695961712340951115423814486328023240865) := by simp only [q11EdgeS005G002082E0LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G002082E0LogH3 = N3.frac (11681648868274877347547981088499115982826840604791) (81315990076925506488185742728490078447156555672077) := by simp only [q11EdgeS005G002082E0LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1027643819219894268913249 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (81315990076925506488185742728490078447156555672077 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (83563874606298751454951019600368020739192342468190223084762897265604648173 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7358884847975412065889 : Int) * (11681648868274877347547981088499115982826840604791 : Int) * (83563874606298751454951019600368020739192342468190223084762897265604648173 : Int) = (85963908856117115199248287582688575461003975210640152742455099501074199 : Int) * 1027643819219894268913249 * 81315990076925506488185742728490078447156555672077 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G002082E0LogY ^ 2) * q11EdgeS005G002082E0LogH3) = N3.frac (85963908856117115199248287582688575461003975210640152742455099501074199) (83563874606298751454951019600368020739192342468190223084762897265604648173) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (83563874606298751454951019600368020739192342468190223084762897265604648173 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (417819373031493757274755098001840103695961712340951115423814486328023240865 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 83563874606298751454951019600368020739192342468190223084762897265604648173 + (85963908856117115199248287582688575461003975210640152742455099501074199 : Int) * 5) * (417819373031493757274755098001840103695961712340951115423814486328023240865 : Int) = (83993694150579337030947261038281463616497362344243423848475172763110019168 : Int) * 5 * 83563874606298751454951019600368020739192342468190223084762897265604648173 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G002082E0LogY ^ 2) * q11EdgeS005G002082E0LogH3)) = N3.frac (83993694150579337030947261038281463616497362344243423848475172763110019168) (417819373031493757274755098001840103695961712340951115423814486328023240865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (417819373031493757274755098001840103695961712340951115423814486328023240865 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (417819373031493757274755098001840103695961712340951115423814486328023240865 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (83993694150579337030947261038281463616497362344243423848475172763110019168 : Int) * 417819373031493757274755098001840103695961712340951115423814486328023240865 = (83993694150579337030947261038281463616497362344243423848475172763110019168 : Int) * 417819373031493757274755098001840103695961712340951115423814486328023240865 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G002082E0LogY ^ 2) * q11EdgeS005G002082E0LogH3)) = q11EdgeS005G002082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G002082E0LogY ^ 2) 2 3 q11EdgeS005G002082E0LogH3 q11EdgeS005G002082E0LogH2 q11EdgeS005G002082E0LogH3_exact hBridge32
theorem q11EdgeS005G002082E0LogH1_exact : hsum (q11EdgeS005G002082E0LogY ^ 2) 1 5 = q11EdgeS005G002082E0LogH1 := by
  have hBridge1 : q11EdgeS005G002082E0LogY = N3.frac (-85783942833) (1013727684943) := by simp only [q11EdgeS005G002082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1013727684943 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1013727684943 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1027643819219894268913249 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-85783942833 : Int) * (-85783942833 : Int) * (1027643819219894268913249 : Int) = (7358884847975412065889 : Int) * 1013727684943 * 1013727684943 := by decide +kernel
  have hBridge6 : (q11EdgeS005G002082E0LogY * q11EdgeS005G002082E0LogY) = N3.frac (7358884847975412065889) (1027643819219894268913249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082E0LogY ^ 2) = (q11EdgeS005G002082E0LogY * q11EdgeS005G002082E0LogY) := pow_two q11EdgeS005G002082E0LogY
  have hBridge8 : (q11EdgeS005G002082E0LogY ^ 2) = N3.frac (7358884847975412065889) (1027643819219894268913249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082E0LogH1 = N3.frac (431223796015776475417884974030941768332102961319717333330504652802052255191295295923081518323601441) (1288108488738437812713122239513412468043809459094553507493735616183652654235535893089733275550161155) := by simp only [q11EdgeS005G002082E0LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G002082E0LogH2 = N3.frac (83993694150579337030947261038281463616497362344243423848475172763110019168) (417819373031493757274755098001840103695961712340951115423814486328023240865) := by simp only [q11EdgeS005G002082E0LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1027643819219894268913249 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (417819373031493757274755098001840103695961712340951115423814486328023240865 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (429369496246145937571040746504470822681269819698184502497911872061217551411845297696577758516720385 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7358884847975412065889 : Int) * (83993694150579337030947261038281463616497362344243423848475172763110019168 : Int) * (429369496246145937571040746504470822681269819698184502497911872061217551411845297696577758516720385 : Int) = (618099923210179282281409175490315216944380540510943610864260246944901259816666075501253268960352 : Int) * 1027643819219894268913249 * 417819373031493757274755098001840103695961712340951115423814486328023240865 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G002082E0LogY ^ 2) * q11EdgeS005G002082E0LogH2) = N3.frac (618099923210179282281409175490315216944380540510943610864260246944901259816666075501253268960352) (429369496246145937571040746504470822681269819698184502497911872061217551411845297696577758516720385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (429369496246145937571040746504470822681269819698184502497911872061217551411845297696577758516720385 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1288108488738437812713122239513412468043809459094553507493735616183652654235535893089733275550161155 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 429369496246145937571040746504470822681269819698184502497911872061217551411845297696577758516720385 + (618099923210179282281409175490315216944380540510943610864260246944901259816666075501253268960352 : Int) * 3) * (1288108488738437812713122239513412468043809459094553507493735616183652654235535893089733275550161155 : Int) = (431223796015776475417884974030941768332102961319717333330504652802052255191295295923081518323601441 : Int) * 3 * 429369496246145937571040746504470822681269819698184502497911872061217551411845297696577758516720385 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G002082E0LogY ^ 2) * q11EdgeS005G002082E0LogH2)) = N3.frac (431223796015776475417884974030941768332102961319717333330504652802052255191295295923081518323601441) (1288108488738437812713122239513412468043809459094553507493735616183652654235535893089733275550161155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1288108488738437812713122239513412468043809459094553507493735616183652654235535893089733275550161155 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1288108488738437812713122239513412468043809459094553507493735616183652654235535893089733275550161155 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (431223796015776475417884974030941768332102961319717333330504652802052255191295295923081518323601441 : Int) * 1288108488738437812713122239513412468043809459094553507493735616183652654235535893089733275550161155 = (431223796015776475417884974030941768332102961319717333330504652802052255191295295923081518323601441 : Int) * 1288108488738437812713122239513412468043809459094553507493735616183652654235535893089733275550161155 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G002082E0LogY ^ 2) * q11EdgeS005G002082E0LogH2)) = q11EdgeS005G002082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G002082E0LogY ^ 2) 1 4 q11EdgeS005G002082E0LogH2 q11EdgeS005G002082E0LogH1 q11EdgeS005G002082E0LogH2_exact hBridge32
theorem q11EdgeS005G002082E0LogH0_exact : hsum (q11EdgeS005G002082E0LogY ^ 2) 0 6 = q11EdgeS005G002082E0LogH0 := by
  have hBridge1 : q11EdgeS005G002082E0LogY = N3.frac (-85783942833) (1013727684943) := by simp only [q11EdgeS005G002082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1013727684943 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1013727684943 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1027643819219894268913249 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-85783942833 : Int) * (-85783942833 : Int) * (1027643819219894268913249 : Int) = (7358884847975412065889 : Int) * 1013727684943 * 1013727684943 := by decide +kernel
  have hBridge6 : (q11EdgeS005G002082E0LogY * q11EdgeS005G002082E0LogY) = N3.frac (7358884847975412065889) (1027643819219894268913249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082E0LogY ^ 2) = (q11EdgeS005G002082E0LogY * q11EdgeS005G002082E0LogY) := pow_two q11EdgeS005G002082E0LogY
  have hBridge8 : (q11EdgeS005G002082E0LogY ^ 2) = N3.frac (7358884847975412065889) (1027643819219894268913249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082E0LogH0 = N3.frac (442296684398440445911410830712222561784247161259986371634077045697132623683638139634026632945537498396656999013420377329548) (441238908978911466787536168383119531085841498269400848169440439405698807679824147466598026868129670386767251207889554880865) := by simp only [q11EdgeS005G002082E0LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G002082E0LogH1 = N3.frac (431223796015776475417884974030941768332102961319717333330504652802052255191295295923081518323601441) (1288108488738437812713122239513412468043809459094553507493735616183652654235535893089733275550161155) := by simp only [q11EdgeS005G002082E0LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1027643819219894268913249 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1288108488738437812713122239513412468043809459094553507493735616183652654235535893089733275550161155 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (441238908978911466787536168383119531085841498269400848169440439405698807679824147466598026868129670386767251207889554880865 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7358884847975412065889 : Int) * (431223796015776475417884974030941768332102961319717333330504652802052255191295295923081518323601441 : Int) * (441238908978911466787536168383119531085841498269400848169440439405698807679824147466598026868129670386767251207889554880865 : Int) = (1057775419528979123874662329103030698405662990585523464636606291433816003813992167428606077407828009889747805530822448683 : Int) * 1027643819219894268913249 * 1288108488738437812713122239513412468043809459094553507493735616183652654235535893089733275550161155 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G002082E0LogY ^ 2) * q11EdgeS005G002082E0LogH1) = N3.frac (1057775419528979123874662329103030698405662990585523464636606291433816003813992167428606077407828009889747805530822448683) (441238908978911466787536168383119531085841498269400848169440439405698807679824147466598026868129670386767251207889554880865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (441238908978911466787536168383119531085841498269400848169440439405698807679824147466598026868129670386767251207889554880865 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (441238908978911466787536168383119531085841498269400848169440439405698807679824147466598026868129670386767251207889554880865 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 441238908978911466787536168383119531085841498269400848169440439405698807679824147466598026868129670386767251207889554880865 + (1057775419528979123874662329103030698405662990585523464636606291433816003813992167428606077407828009889747805530822448683 : Int) * 1) * (441238908978911466787536168383119531085841498269400848169440439405698807679824147466598026868129670386767251207889554880865 : Int) = (442296684398440445911410830712222561784247161259986371634077045697132623683638139634026632945537498396656999013420377329548 : Int) * 1 * 441238908978911466787536168383119531085841498269400848169440439405698807679824147466598026868129670386767251207889554880865 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G002082E0LogY ^ 2) * q11EdgeS005G002082E0LogH1)) = N3.frac (442296684398440445911410830712222561784247161259986371634077045697132623683638139634026632945537498396656999013420377329548) (441238908978911466787536168383119531085841498269400848169440439405698807679824147466598026868129670386767251207889554880865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (441238908978911466787536168383119531085841498269400848169440439405698807679824147466598026868129670386767251207889554880865 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (441238908978911466787536168383119531085841498269400848169440439405698807679824147466598026868129670386767251207889554880865 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (442296684398440445911410830712222561784247161259986371634077045697132623683638139634026632945537498396656999013420377329548 : Int) * 441238908978911466787536168383119531085841498269400848169440439405698807679824147466598026868129670386767251207889554880865 = (442296684398440445911410830712222561784247161259986371634077045697132623683638139634026632945537498396656999013420377329548 : Int) * 441238908978911466787536168383119531085841498269400848169440439405698807679824147466598026868129670386767251207889554880865 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G002082E0LogY ^ 2) * q11EdgeS005G002082E0LogH1)) = q11EdgeS005G002082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G002082E0LogY ^ 2) 0 5 q11EdgeS005G002082E0LogH1 q11EdgeS005G002082E0LogH0 q11EdgeS005G002082E0LogH1_exact hBridge32
theorem q11EdgeS005G002082E0LogP0_exact : (q11EdgeS005G002082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G002082E0LogP0 := by
  have hBridge1 : q11EdgeS005G002082E0LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G002082E0LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G002082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G002082E0LogP1_exact : (q11EdgeS005G002082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G002082E0LogP1 := by
  have hBridge1 : q11EdgeS005G002082E0LogP1 = N3.frac (7358884847975412065889) (1027643819219894268913249) := by simp only [q11EdgeS005G002082E0LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G002082E0LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G002082E0LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G002082E0LogY = N3.frac (-85783942833) (1013727684943) := by simp only [q11EdgeS005G002082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1013727684943 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1013727684943 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1027643819219894268913249 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-85783942833 : Int) * (-85783942833 : Int) * (1027643819219894268913249 : Int) = (7358884847975412065889 : Int) * 1013727684943 * 1013727684943 := by decide +kernel
  have hBridge8 : (q11EdgeS005G002082E0LogY * q11EdgeS005G002082E0LogY) = N3.frac (7358884847975412065889) (1027643819219894268913249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082E0LogY ^ 2) = (q11EdgeS005G002082E0LogY * q11EdgeS005G002082E0LogY) := pow_two q11EdgeS005G002082E0LogY
  have hBridge10 : (q11EdgeS005G002082E0LogY ^ 2) = N3.frac (7358884847975412065889) (1027643819219894268913249) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1027643819219894268913249 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1027643819219894268913249 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (7358884847975412065889 : Int) * (1027643819219894268913249 : Int) = (7358884847975412065889 : Int) * 1 * 1027643819219894268913249 := by decide +kernel
  have hBridge15 : (q11EdgeS005G002082E0LogP0 * (q11EdgeS005G002082E0LogY ^ 2)) = N3.frac (7358884847975412065889) (1027643819219894268913249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1027643819219894268913249 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1027643819219894268913249 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (7358884847975412065889 : Int) * 1027643819219894268913249 = (7358884847975412065889 : Int) * 1027643819219894268913249 := by decide +kernel
  have hBridge19 : (q11EdgeS005G002082E0LogP0 * (q11EdgeS005G002082E0LogY ^ 2)) = q11EdgeS005G002082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082E0LogY ^ 2) 0 q11EdgeS005G002082E0LogP0 q11EdgeS005G002082E0LogP1 q11EdgeS005G002082E0LogP0_exact hBridge19
theorem q11EdgeS005G002082E0LogP2_exact : (q11EdgeS005G002082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G002082E0LogP2 := by
  have hBridge1 : q11EdgeS005G002082E0LogP2 = N3.frac (54153186205762103552454484066247846877360321) (1056051819180850733612801853616754265547487736001) := by simp only [q11EdgeS005G002082E0LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G002082E0LogP1 = N3.frac (7358884847975412065889) (1027643819219894268913249) := by simp only [q11EdgeS005G002082E0LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G002082E0LogY = N3.frac (-85783942833) (1013727684943) := by simp only [q11EdgeS005G002082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1013727684943 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1013727684943 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1027643819219894268913249 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-85783942833 : Int) * (-85783942833 : Int) * (1027643819219894268913249 : Int) = (7358884847975412065889 : Int) * 1013727684943 * 1013727684943 := by decide +kernel
  have hBridge8 : (q11EdgeS005G002082E0LogY * q11EdgeS005G002082E0LogY) = N3.frac (7358884847975412065889) (1027643819219894268913249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082E0LogY ^ 2) = (q11EdgeS005G002082E0LogY * q11EdgeS005G002082E0LogY) := pow_two q11EdgeS005G002082E0LogY
  have hBridge10 : (q11EdgeS005G002082E0LogY ^ 2) = N3.frac (7358884847975412065889) (1027643819219894268913249) := hBridge9.trans hBridge8
  have hInt11 : (1027643819219894268913249 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1027643819219894268913249 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1056051819180850733612801853616754265547487736001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7358884847975412065889 : Int) * (7358884847975412065889 : Int) * (1056051819180850733612801853616754265547487736001 : Int) = (54153186205762103552454484066247846877360321 : Int) * 1027643819219894268913249 * 1027643819219894268913249 := by decide +kernel
  have hBridge15 : (q11EdgeS005G002082E0LogP1 * (q11EdgeS005G002082E0LogY ^ 2)) = N3.frac (54153186205762103552454484066247846877360321) (1056051819180850733612801853616754265547487736001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1056051819180850733612801853616754265547487736001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1056051819180850733612801853616754265547487736001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (54153186205762103552454484066247846877360321 : Int) * 1056051819180850733612801853616754265547487736001 = (54153186205762103552454484066247846877360321 : Int) * 1056051819180850733612801853616754265547487736001 := by decide +kernel
  have hBridge19 : (q11EdgeS005G002082E0LogP1 * (q11EdgeS005G002082E0LogY ^ 2)) = q11EdgeS005G002082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082E0LogY ^ 2) 1 q11EdgeS005G002082E0LogP1 q11EdgeS005G002082E0LogP2 q11EdgeS005G002082E0LogP1_exact hBridge19
theorem q11EdgeS005G002082E0LogP3_exact : (q11EdgeS005G002082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G002082E0LogP3 := by
  have hBridge1 : q11EdgeS005G002082E0LogP3 = N3.frac (398507061439173839150436283314080198711883579025300055329646190369) (1085245124757126642272091163641143126483017434651821079022894769683177249) := by simp only [q11EdgeS005G002082E0LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G002082E0LogP2 = N3.frac (54153186205762103552454484066247846877360321) (1056051819180850733612801853616754265547487736001) := by simp only [q11EdgeS005G002082E0LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G002082E0LogY = N3.frac (-85783942833) (1013727684943) := by simp only [q11EdgeS005G002082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1013727684943 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1013727684943 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1027643819219894268913249 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-85783942833 : Int) * (-85783942833 : Int) * (1027643819219894268913249 : Int) = (7358884847975412065889 : Int) * 1013727684943 * 1013727684943 := by decide +kernel
  have hBridge8 : (q11EdgeS005G002082E0LogY * q11EdgeS005G002082E0LogY) = N3.frac (7358884847975412065889) (1027643819219894268913249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082E0LogY ^ 2) = (q11EdgeS005G002082E0LogY * q11EdgeS005G002082E0LogY) := pow_two q11EdgeS005G002082E0LogY
  have hBridge10 : (q11EdgeS005G002082E0LogY ^ 2) = N3.frac (7358884847975412065889) (1027643819219894268913249) := hBridge9.trans hBridge8
  have hInt11 : (1056051819180850733612801853616754265547487736001 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1027643819219894268913249 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1085245124757126642272091163641143126483017434651821079022894769683177249 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (54153186205762103552454484066247846877360321 : Int) * (7358884847975412065889 : Int) * (1085245124757126642272091163641143126483017434651821079022894769683177249 : Int) = (398507061439173839150436283314080198711883579025300055329646190369 : Int) * 1056051819180850733612801853616754265547487736001 * 1027643819219894268913249 := by decide +kernel
  have hBridge15 : (q11EdgeS005G002082E0LogP2 * (q11EdgeS005G002082E0LogY ^ 2)) = N3.frac (398507061439173839150436283314080198711883579025300055329646190369) (1085245124757126642272091163641143126483017434651821079022894769683177249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1085245124757126642272091163641143126483017434651821079022894769683177249 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1085245124757126642272091163641143126483017434651821079022894769683177249 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (398507061439173839150436283314080198711883579025300055329646190369 : Int) * 1085245124757126642272091163641143126483017434651821079022894769683177249 = (398507061439173839150436283314080198711883579025300055329646190369 : Int) * 1085245124757126642272091163641143126483017434651821079022894769683177249 := by decide +kernel
  have hBridge19 : (q11EdgeS005G002082E0LogP2 * (q11EdgeS005G002082E0LogY ^ 2)) = q11EdgeS005G002082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082E0LogY ^ 2) 2 q11EdgeS005G002082E0LogP2 q11EdgeS005G002082E0LogP3 q11EdgeS005G002082E0LogP2_exact hBridge19
theorem q11EdgeS005G002082E0LogP4_exact : (q11EdgeS005G002082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G002082E0LogP4 := by
  have hBridge1 : q11EdgeS005G002082E0LogP4 = N3.frac (2932567576235942973192700122678114159806678854584793605305118056144907633998264865223041) (1115245444795184253431274666245378760211090440774505201293277589769396237433364409601500671472001) := by simp only [q11EdgeS005G002082E0LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G002082E0LogP3 = N3.frac (398507061439173839150436283314080198711883579025300055329646190369) (1085245124757126642272091163641143126483017434651821079022894769683177249) := by simp only [q11EdgeS005G002082E0LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G002082E0LogY = N3.frac (-85783942833) (1013727684943) := by simp only [q11EdgeS005G002082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1013727684943 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1013727684943 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1027643819219894268913249 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-85783942833 : Int) * (-85783942833 : Int) * (1027643819219894268913249 : Int) = (7358884847975412065889 : Int) * 1013727684943 * 1013727684943 := by decide +kernel
  have hBridge8 : (q11EdgeS005G002082E0LogY * q11EdgeS005G002082E0LogY) = N3.frac (7358884847975412065889) (1027643819219894268913249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082E0LogY ^ 2) = (q11EdgeS005G002082E0LogY * q11EdgeS005G002082E0LogY) := pow_two q11EdgeS005G002082E0LogY
  have hBridge10 : (q11EdgeS005G002082E0LogY ^ 2) = N3.frac (7358884847975412065889) (1027643819219894268913249) := hBridge9.trans hBridge8
  have hInt11 : (1085245124757126642272091163641143126483017434651821079022894769683177249 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1027643819219894268913249 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1115245444795184253431274666245378760211090440774505201293277589769396237433364409601500671472001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (398507061439173839150436283314080198711883579025300055329646190369 : Int) * (7358884847975412065889 : Int) * (1115245444795184253431274666245378760211090440774505201293277589769396237433364409601500671472001 : Int) = (2932567576235942973192700122678114159806678854584793605305118056144907633998264865223041 : Int) * 1085245124757126642272091163641143126483017434651821079022894769683177249 * 1027643819219894268913249 := by decide +kernel
  have hBridge15 : (q11EdgeS005G002082E0LogP3 * (q11EdgeS005G002082E0LogY ^ 2)) = N3.frac (2932567576235942973192700122678114159806678854584793605305118056144907633998264865223041) (1115245444795184253431274666245378760211090440774505201293277589769396237433364409601500671472001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1115245444795184253431274666245378760211090440774505201293277589769396237433364409601500671472001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1115245444795184253431274666245378760211090440774505201293277589769396237433364409601500671472001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2932567576235942973192700122678114159806678854584793605305118056144907633998264865223041 : Int) * 1115245444795184253431274666245378760211090440774505201293277589769396237433364409601500671472001 = (2932567576235942973192700122678114159806678854584793605305118056144907633998264865223041 : Int) * 1115245444795184253431274666245378760211090440774505201293277589769396237433364409601500671472001 := by decide +kernel
  have hBridge19 : (q11EdgeS005G002082E0LogP3 * (q11EdgeS005G002082E0LogY ^ 2)) = q11EdgeS005G002082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082E0LogY ^ 2) 3 q11EdgeS005G002082E0LogP3 q11EdgeS005G002082E0LogP4 q11EdgeS005G002082E0LogP3_exact hBridge19
theorem q11EdgeS005G002082E0LogP5_exact : (q11EdgeS005G002082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G002082E0LogP5 := by
  have hBridge1 : q11EdgeS005G002082E0LogP5 = N3.frac (21580427102426659840079286781768899921893028544382970249112857824786197697373793587407668315388337572572948449) (1146075088256912900746847190605505275547640255245197008232312829625191708259283499913241628228908234770824029111401441249) := by simp only [q11EdgeS005G002082E0LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G002082E0LogP4 = N3.frac (2932567576235942973192700122678114159806678854584793605305118056144907633998264865223041) (1115245444795184253431274666245378760211090440774505201293277589769396237433364409601500671472001) := by simp only [q11EdgeS005G002082E0LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G002082E0LogY = N3.frac (-85783942833) (1013727684943) := by simp only [q11EdgeS005G002082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1013727684943 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1013727684943 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1027643819219894268913249 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-85783942833 : Int) * (-85783942833 : Int) * (1027643819219894268913249 : Int) = (7358884847975412065889 : Int) * 1013727684943 * 1013727684943 := by decide +kernel
  have hBridge8 : (q11EdgeS005G002082E0LogY * q11EdgeS005G002082E0LogY) = N3.frac (7358884847975412065889) (1027643819219894268913249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082E0LogY ^ 2) = (q11EdgeS005G002082E0LogY * q11EdgeS005G002082E0LogY) := pow_two q11EdgeS005G002082E0LogY
  have hBridge10 : (q11EdgeS005G002082E0LogY ^ 2) = N3.frac (7358884847975412065889) (1027643819219894268913249) := hBridge9.trans hBridge8
  have hInt11 : (1115245444795184253431274666245378760211090440774505201293277589769396237433364409601500671472001 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1027643819219894268913249 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1146075088256912900746847190605505275547640255245197008232312829625191708259283499913241628228908234770824029111401441249 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2932567576235942973192700122678114159806678854584793605305118056144907633998264865223041 : Int) * (7358884847975412065889 : Int) * (1146075088256912900746847190605505275547640255245197008232312829625191708259283499913241628228908234770824029111401441249 : Int) = (21580427102426659840079286781768899921893028544382970249112857824786197697373793587407668315388337572572948449 : Int) * 1115245444795184253431274666245378760211090440774505201293277589769396237433364409601500671472001 * 1027643819219894268913249 := by decide +kernel
  have hBridge15 : (q11EdgeS005G002082E0LogP4 * (q11EdgeS005G002082E0LogY ^ 2)) = N3.frac (21580427102426659840079286781768899921893028544382970249112857824786197697373793587407668315388337572572948449) (1146075088256912900746847190605505275547640255245197008232312829625191708259283499913241628228908234770824029111401441249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1146075088256912900746847190605505275547640255245197008232312829625191708259283499913241628228908234770824029111401441249 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1146075088256912900746847190605505275547640255245197008232312829625191708259283499913241628228908234770824029111401441249 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (21580427102426659840079286781768899921893028544382970249112857824786197697373793587407668315388337572572948449 : Int) * 1146075088256912900746847190605505275547640255245197008232312829625191708259283499913241628228908234770824029111401441249 = (21580427102426659840079286781768899921893028544382970249112857824786197697373793587407668315388337572572948449 : Int) * 1146075088256912900746847190605505275547640255245197008232312829625191708259283499913241628228908234770824029111401441249 := by decide +kernel
  have hBridge19 : (q11EdgeS005G002082E0LogP4 * (q11EdgeS005G002082E0LogY ^ 2)) = q11EdgeS005G002082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082E0LogY ^ 2) 4 q11EdgeS005G002082E0LogP4 q11EdgeS005G002082E0LogP5 q11EdgeS005G002082E0LogP4_exact hBridge19
theorem q11EdgeS005G002082E0LogP6_exact : (q11EdgeS005G002082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G002082E0LogP6 := by
  have hBridge1 : q11EdgeS005G002082E0LogP6 = N3.frac (158807878016885473008727861256648160972440984284782876443191864177161728870337745211008607210655628530881259904418951414794988356161) (1177756980809111370125799185688284429768635857648282775390311067542183671871295642444251197296916192939230111515532467661709074070552115551208001) := by simp only [q11EdgeS005G002082E0LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G002082E0LogP5 = N3.frac (21580427102426659840079286781768899921893028544382970249112857824786197697373793587407668315388337572572948449) (1146075088256912900746847190605505275547640255245197008232312829625191708259283499913241628228908234770824029111401441249) := by simp only [q11EdgeS005G002082E0LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G002082E0LogY = N3.frac (-85783942833) (1013727684943) := by simp only [q11EdgeS005G002082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1013727684943 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1013727684943 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1027643819219894268913249 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-85783942833 : Int) * (-85783942833 : Int) * (1027643819219894268913249 : Int) = (7358884847975412065889 : Int) * 1013727684943 * 1013727684943 := by decide +kernel
  have hBridge8 : (q11EdgeS005G002082E0LogY * q11EdgeS005G002082E0LogY) = N3.frac (7358884847975412065889) (1027643819219894268913249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082E0LogY ^ 2) = (q11EdgeS005G002082E0LogY * q11EdgeS005G002082E0LogY) := pow_two q11EdgeS005G002082E0LogY
  have hBridge10 : (q11EdgeS005G002082E0LogY ^ 2) = N3.frac (7358884847975412065889) (1027643819219894268913249) := hBridge9.trans hBridge8
  have hInt11 : (1146075088256912900746847190605505275547640255245197008232312829625191708259283499913241628228908234770824029111401441249 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1027643819219894268913249 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1177756980809111370125799185688284429768635857648282775390311067542183671871295642444251197296916192939230111515532467661709074070552115551208001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (21580427102426659840079286781768899921893028544382970249112857824786197697373793587407668315388337572572948449 : Int) * (7358884847975412065889 : Int) * (1177756980809111370125799185688284429768635857648282775390311067542183671871295642444251197296916192939230111515532467661709074070552115551208001 : Int) = (158807878016885473008727861256648160972440984284782876443191864177161728870337745211008607210655628530881259904418951414794988356161 : Int) * 1146075088256912900746847190605505275547640255245197008232312829625191708259283499913241628228908234770824029111401441249 * 1027643819219894268913249 := by decide +kernel
  have hBridge15 : (q11EdgeS005G002082E0LogP5 * (q11EdgeS005G002082E0LogY ^ 2)) = N3.frac (158807878016885473008727861256648160972440984284782876443191864177161728870337745211008607210655628530881259904418951414794988356161) (1177756980809111370125799185688284429768635857648282775390311067542183671871295642444251197296916192939230111515532467661709074070552115551208001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1177756980809111370125799185688284429768635857648282775390311067542183671871295642444251197296916192939230111515532467661709074070552115551208001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1177756980809111370125799185688284429768635857648282775390311067542183671871295642444251197296916192939230111515532467661709074070552115551208001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (158807878016885473008727861256648160972440984284782876443191864177161728870337745211008607210655628530881259904418951414794988356161 : Int) * 1177756980809111370125799185688284429768635857648282775390311067542183671871295642444251197296916192939230111515532467661709074070552115551208001 = (158807878016885473008727861256648160972440984284782876443191864177161728870337745211008607210655628530881259904418951414794988356161 : Int) * 1177756980809111370125799185688284429768635857648282775390311067542183671871295642444251197296916192939230111515532467661709074070552115551208001 := by decide +kernel
  have hBridge19 : (q11EdgeS005G002082E0LogP5 * (q11EdgeS005G002082E0LogY ^ 2)) = q11EdgeS005G002082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082E0LogY ^ 2) 5 q11EdgeS005G002082E0LogP5 q11EdgeS005G002082E0LogP6 q11EdgeS005G002082E0LogP5_exact hBridge19
def q11EdgeS005G002082E0LogPositive : QI := ⟨((668857158551 : Rat) / 549755813888), ((83607144819 : Rat) / 68719476736)⟩
theorem q11EdgeS005G002082E0LogPositive_exact : logPos q11EdgeS005G002082E0LogArgument q11EdgeS005G002082E0LogK = q11EdgeS005G002082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G002082E0LogArgument q11EdgeS005G002082E0LogK q11EdgeS005G002082E0LogDown q11EdgeS005G002082E0LogUp q11EdgeS005G002082E0LogY q11EdgeS005G002082E0LogH0 q11EdgeS005G002082E0LogP6 q11EdgeS005G002082E0LogPositive
    q11EdgeS005G002082E0LogDown_exact q11EdgeS005G002082E0LogUp_exact q11EdgeS005G002082E0LogY_exact q11EdgeS005G002082E0LogH0_exact q11EdgeS005G002082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G002082E0LogDown = N3.frac (463971871055) (549755813888) := by simp only [q11EdgeS005G002082E0LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G002082E0LogUp = N3.frac (927943742111) (1099511627776) := by simp only [q11EdgeS005G002082E0LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G002082E0LogY = N3.frac (-85783942833) (1013727684943) := by simp only [q11EdgeS005G002082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G002082E0LogH0 = N3.frac (442296684398440445911410830712222561784247161259986371634077045697132623683638139634026632945537498396656999013420377329548) (441238908978911466787536168383119531085841498269400848169440439405698807679824147466598026868129670386767251207889554880865) := by simp only [q11EdgeS005G002082E0LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G002082E0LogP6 = N3.frac (158807878016885473008727861256648160972440984284782876443191864177161728870337745211008607210655628530881259904418951414794988356161) (1177756980809111370125799185688284429768635857648282775390311067542183671871295642444251197296916192939230111515532467661709074070552115551208001) := by simp only [q11EdgeS005G002082E0LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (463971871055 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G002082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1013727684943 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-85783942833 : Int) * 1 < (0 : Int) * 1013727684943 := by decide +kernel
  have hBridge16 : q11EdgeS005G002082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G002082E0LogY) = N3.frac (85783942833) (1013727684943) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-85783942833) (1013727684943))
  have hInt18 : (1013727684943 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (441238908978911466787536168383119531085841498269400848169440439405698807679824147466598026868129670386767251207889554880865 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (447296097705967017234685473221900393728097825045678262750487496038463723070403522180663056197000803509507228988741598886210022619315695 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-85783942833 : Int) * (442296684398440445911410830712222561784247161259986371634077045697132623683638139634026632945537498396656999013420377329548 : Int) * (447296097705967017234685473221900393728097825045678262750487496038463723070403522180663056197000803509507228988741598886210022619315695 : Int) = (-37941953489661258206419495284194340914472668961469203154616758082800353622096516047823812222199463164916653161676591048635234833729484 : Int) * 1013727684943 * 441238908978911466787536168383119531085841498269400848169440439405698807679824147466598026868129670386767251207889554880865 := by decide +kernel
  have hBridge22 : (q11EdgeS005G002082E0LogY * q11EdgeS005G002082E0LogH0) = N3.frac (-37941953489661258206419495284194340914472668961469203154616758082800353622096516047823812222199463164916653161676591048635234833729484) (447296097705967017234685473221900393728097825045678262750487496038463723070403522180663056197000803509507228988741598886210022619315695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (447296097705967017234685473221900393728097825045678262750487496038463723070403522180663056197000803509507228988741598886210022619315695 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (447296097705967017234685473221900393728097825045678262750487496038463723070403522180663056197000803509507228988741598886210022619315695 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-37941953489661258206419495284194340914472668961469203154616758082800353622096516047823812222199463164916653161676591048635234833729484 : Int) * (447296097705967017234685473221900393728097825045678262750487496038463723070403522180663056197000803509507228988741598886210022619315695 : Int) = (-75883906979322516412838990568388681828945337922938406309233516165600707244193032095647624444398926329833306323353182097270469667458968 : Int) * 1 * 447296097705967017234685473221900393728097825045678262750487496038463723070403522180663056197000803509507228988741598886210022619315695 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G002082E0LogY * q11EdgeS005G002082E0LogH0)) = N3.frac (-75883906979322516412838990568388681828945337922938406309233516165600707244193032095647624444398926329833306323353182097270469667458968) (447296097705967017234685473221900393728097825045678262750487496038463723070403522180663056197000803509507228988741598886210022619315695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1013727684943 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1177756980809111370125799185688284429768635857648282775390311067542183671871295642444251197296916192939230111515532467661709074070552115551208001 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1193924857581077748238685219185499153026672101084970998235842891732168762680983680268934656174958791661374863631396453628656352144316905547557115220788828943 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (85783942833 : Int) * (158807878016885473008727861256648160972440984284782876443191864177161728870337745211008607210655628530881259904418951414794988356161 : Int) * (1193924857581077748238685219185499153026672101084970998235842891732168762680983680268934656174958791661374863631396453628656352144316905547557115220788828943 : Int) = (13623165929230540825288875360094661382054459084352065664620073248624342333608498804583281883229834026342801774751690372248577751559815867344113 : Int) * 1013727684943 * 1177756980809111370125799185688284429768635857648282775390311067542183671871295642444251197296916192939230111515532467661709074070552115551208001 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G002082E0LogY) * q11EdgeS005G002082E0LogP6) = N3.frac (13623165929230540825288875360094661382054459084352065664620073248624342333608498804583281883229834026342801774751690372248577751559815867344113) (1193924857581077748238685219185499153026672101084970998235842891732168762680983680268934656174958791661374863631396453628656352144316905547557115220788828943) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1013727684943 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1013727684943 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (1027643819219894268913249 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-85783942833 : Int) * (-85783942833 : Int) * (1027643819219894268913249 : Int) = (7358884847975412065889 : Int) * 1013727684943 * 1013727684943 := by decide +kernel
  have hBridge37 : (q11EdgeS005G002082E0LogY * q11EdgeS005G002082E0LogY) = N3.frac (7358884847975412065889) (1027643819219894268913249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G002082E0LogY ^ 2) = (q11EdgeS005G002082E0LogY * q11EdgeS005G002082E0LogY) := pow_two q11EdgeS005G002082E0LogY
  have hBridge39 : (q11EdgeS005G002082E0LogY ^ 2) = N3.frac (7358884847975412065889) (1027643819219894268913249) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1027643819219894268913249 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1027643819219894268913249 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 1027643819219894268913249 - (7358884847975412065889 : Int) * 1) * (1027643819219894268913249 : Int) = (1020284934371918856847360 : Int) * 1 * 1027643819219894268913249 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G002082E0LogY ^ 2)) = N3.frac (1020284934371918856847360) (1027643819219894268913249) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1193924857581077748238685219185499153026672101084970998235842891732168762680983680268934656174958791661374863631396453628656352144316905547557115220788828943 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (1027643819219894268913249 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (1185375245955189514068977219046104226010226531280225010576970321091854225577828518198605839420610944269879086422671230009636686575473267581215770269995499520 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (1020284934371918856847360 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (13623165929230540825288875360094661382054459084352065664620073248624342333608498804583281883229834026342801774751690372248577751559815867344113 : Int) * 1027643819219894268913249 * (1185375245955189514068977219046104226010226531280225010576970321091854225577828518198605839420610944269879086422671230009636686575473267581215770269995499520 : Int) = (13623165929230540825288875360094661382054459084352065664620073248624342333608498804583281883229834026342801774751690372248577751559815867344113 : Int) * 1193924857581077748238685219185499153026672101084970998235842891732168762680983680268934656174958791661374863631396453628656352144316905547557115220788828943 * (1020284934371918856847360 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G002082E0LogY) * q11EdgeS005G002082E0LogP6) / ((1 : Rat) - (q11EdgeS005G002082E0LogY ^ 2))) = N3.frac (13623165929230540825288875360094661382054459084352065664620073248624342333608498804583281883229834026342801774751690372248577751559815867344113) (1185375245955189514068977219046104226010226531280225010576970321091854225577828518198605839420610944269879086422671230009636686575473267581215770269995499520) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (1185375245955189514068977219046104226010226531280225010576970321091854225577828518198605839420610944269879086422671230009636686575473267581215770269995499520 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (592687622977594757034488609523052113005113265640112505288485160545927112788914259099302919710305472134939543211335615004818343287736633790607885134997749760 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (13623165929230540825288875360094661382054459084352065664620073248624342333608498804583281883229834026342801774751690372248577751559815867344113 : Int) * (592687622977594757034488609523052113005113265640112505288485160545927112788914259099302919710305472134939543211335615004818343287736633790607885134997749760 : Int) = (13623165929230540825288875360094661382054459084352065664620073248624342333608498804583281883229834026342801774751690372248577751559815867344113 : Int) * 1 * 1185375245955189514068977219046104226010226531280225010576970321091854225577828518198605839420610944269879086422671230009636686575473267581215770269995499520 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G002082E0LogY) * q11EdgeS005G002082E0LogP6) / ((1 : Rat) - (q11EdgeS005G002082E0LogY ^ 2)))) = N3.frac (13623165929230540825288875360094661382054459084352065664620073248624342333608498804583281883229834026342801774751690372248577751559815867344113) (592687622977594757034488609523052113005113265640112505288485160545927112788914259099302919710305472134939543211335615004818343287736633790607885134997749760) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS005G002082E0LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS005G002082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS005G002082E0LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G002082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((927943742111 : Int) * 549755813888 - (463971871055 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge71 : (q11EdgeS005G002082E0LogUp - q11EdgeS005G002082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (927943742110 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (463971871055 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 549755813888 * (927943742110 : Int) = (1 : Int) * 1099511627776 * (463971871055 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G002082E0LogUp - q11EdgeS005G002082E0LogDown) / q11EdgeS005G002082E0LogDown) = N3.frac (1) (927943742110) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (447296097705967017234685473221900393728097825045678262750487496038463723070403522180663056197000803509507228988741598886210022619315695 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (592687622977594757034488609523052113005113265640112505288485160545927112788914259099302919710305472134939543211335615004818343287736633790607885134997749760 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (592687622977594757034488609523052113005113265640112505288485160545927112788914259099302919710305472134939543211335615004818343287736633790607885134997749760 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-75883906979322516412838990568388681828945337922938406309233516165600707244193032095647624444398926329833306323353182097270469667458968 : Int) * 592687622977594757034488609523052113005113265640112505288485160545927112788914259099302919710305472134939543211335615004818343287736633790607885134997749760 - (13623165929230540825288875360094661382054459084352065664620073248624342333608498804583281883229834026342801774751690372248577751559815867344113 : Int) * 447296097705967017234685473221900393728097825045678262750487496038463723070403522180663056197000803509507228988741598886210022619315695) * (592687622977594757034488609523052113005113265640112505288485160545927112788914259099302919710305472134939543211335615004818343287736633790607885134997749760 : Int) = (-100549619548432933503394658621342298379471326803605535197641873373433776177605304191817139179498479332729064263311979461684121483288406106109036417060381937 : Int) * 447296097705967017234685473221900393728097825045678262750487496038463723070403522180663056197000803509507228988741598886210022619315695 * 592687622977594757034488609523052113005113265640112505288485160545927112788914259099302919710305472134939543211335615004818343287736633790607885134997749760 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G002082E0LogY * q11EdgeS005G002082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS005G002082E0LogY) * q11EdgeS005G002082E0LogP6) / ((1 : Rat) - (q11EdgeS005G002082E0LogY ^ 2))))) = N3.frac (-100549619548432933503394658621342298379471326803605535197641873373433776177605304191817139179498479332729064263311979461684121483288406106109036417060381937) (592687622977594757034488609523052113005113265640112505288485160545927112788914259099302919710305472134939543211335615004818343287736633790607885134997749760) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G002082E0LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (592687622977594757034488609523052113005113265640112505288485160545927112788914259099302919710305472134939543211335615004818343287736633790607885134997749760 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (56523096368560291007469998314194880772124601902018785981033817343323432234660554799967090579062030042165712662824212551576456383489287737904346955776000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-100549619548432933503394658621342298379471326803605535197641873373433776177605304191817139179498479332729064263311979461684121483288406106109036417060381937 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 592687622977594757034488609523052113005113265640112505288485160545927112788914259099302919710305472134939543211335615004818343287736633790607885134997749760) * (56523096368560291007469998314194880772124601902018785981033817343323432234660554799967090579062030042165712662824212551576456383489287737904346955776000000000000000000000 : Int) = (68768490799995269146987752572720952936658369153613263617822980910871815241904693540626648291026667859790019476691518772768673531766389545388615098580430682072827645294559 : Int) * 592687622977594757034488609523052113005113265640112505288485160545927112788914259099302919710305472134939543211335615004818343287736633790607885134997749760 * 500000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G002082E0LogY * q11EdgeS005G002082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS005G002082E0LogY) * q11EdgeS005G002082E0LogP6) / ((1 : Rat) - (q11EdgeS005G002082E0LogY ^ 2))))) + ((q11EdgeS005G002082E0LogK : Rat) * L2.lo)) = N3.frac (68768490799995269146987752572720952936658369153613263617822980910871815241904693540626648291026667859790019476691518772768673531766389545388615098580430682072827645294559) (56523096368560291007469998314194880772124601902018785981033817343323432234660554799967090579062030042165712662824212551576456383489287737904346955776000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (447296097705967017234685473221900393728097825045678262750487496038463723070403522180663056197000803509507228988741598886210022619315695 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (592687622977594757034488609523052113005113265640112505288485160545927112788914259099302919710305472134939543211335615004818343287736633790607885134997749760 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (592687622977594757034488609523052113005113265640112505288485160545927112788914259099302919710305472134939543211335615004818343287736633790607885134997749760 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-75883906979322516412838990568388681828945337922938406309233516165600707244193032095647624444398926329833306323353182097270469667458968 : Int) * 592687622977594757034488609523052113005113265640112505288485160545927112788914259099302919710305472134939543211335615004818343287736633790607885134997749760 + (13623165929230540825288875360094661382054459084352065664620073248624342333608498804583281883229834026342801774751690372248577751559815867344113 : Int) * 447296097705967017234685473221900393728097825045678262750487496038463723070403522180663056197000803509507228988741598886210022619315695) * (592687622977594757034488609523052113005113265640112505288485160545927112788914259099302919710305472134939543211335615004818343287736633790607885134997749760 : Int) = (-100549619548405687171536197539691720628751137480841426279473169242104536031108055507149922181889312768962604595259293858134618102543908950605916785325693711 : Int) * 447296097705967017234685473221900393728097825045678262750487496038463723070403522180663056197000803509507228988741598886210022619315695 * 592687622977594757034488609523052113005113265640112505288485160545927112788914259099302919710305472134939543211335615004818343287736633790607885134997749760 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G002082E0LogY * q11EdgeS005G002082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS005G002082E0LogY) * q11EdgeS005G002082E0LogP6) / ((1 : Rat) - (q11EdgeS005G002082E0LogY ^ 2))))) = N3.frac (-100549619548405687171536197539691720628751137480841426279473169242104536031108055507149922181889312768962604595259293858134618102543908950605916785325693711) (592687622977594757034488609523052113005113265640112505288485160545927112788914259099302919710305472134939543211335615004818343287736633790607885134997749760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (592687622977594757034488609523052113005113265640112505288485160545927112788914259099302919710305472134939543211335615004818343287736633790607885134997749760 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (927943742110 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (118537524595518951406897721904610422601022653128022501057697032109185422557782851819860583942061094426987908642267123000963668657547326758121577026999549952 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-100549619548405687171536197539691720628751137480841426279473169242104536031108055507149922181889312768962604595259293858134618102543908950605916785325693711 : Int) * 927943742110 + (1 : Int) * 592687622977594757034488609523052113005113265640112505288485160545927112788914259099302919710305472134939543211335615004818343287736633790607885134997749760) * (118537524595518951406897721904610422601022653128022501057697032109185422557782851819860583942061094426987908642267123000963668657547326758121577026999549952 : Int) = (-20109923909553395288726319888575259328121761895866956388163688661867460885778290166453500108761752278969104992403568323097819607581711231531684765120028419 : Int) * 592687622977594757034488609523052113005113265640112505288485160545927112788914259099302919710305472134939543211335615004818343287736633790607885134997749760 * 927943742110 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G002082E0LogY * q11EdgeS005G002082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS005G002082E0LogY) * q11EdgeS005G002082E0LogP6) / ((1 : Rat) - (q11EdgeS005G002082E0LogY ^ 2))))) + ((q11EdgeS005G002082E0LogUp - q11EdgeS005G002082E0LogDown) / q11EdgeS005G002082E0LogDown)) = N3.frac (-20109923909553395288726319888575259328121761895866956388163688661867460885778290166453500108761752278969104992403568323097819607581711231531684765120028419) (118537524595518951406897721904610422601022653128022501057697032109185422557782851819860583942061094426987908642267123000963668657547326758121577026999549952) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G002082E0LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (118537524595518951406897721904610422601022653128022501057697032109185422557782851819860583942061094426987908642267123000963668657547326758121577026999549952 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (56523096368560291007469998314194880772124601902018785981033817343323432234660554799967090579062030042165712662824212551576456383489287737904346955776000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-20109923909553395288726319888575259328121761895866956388163688661867460885778290166453500108761752278969104992403568323097819607581711231531684765120028419 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 118537524595518951406897721904610422601022653128022501057697032109185422557782851819860583942061094426987908642267123000963668657547326758121577026999549952) * (56523096368560291007469998314194880772124601902018785981033817343323432234660554799967090579062030042165712662824212551576456383489287737904346955776000000000000000000000 : Int) = (68768490800058779761473343929420056411554942653609149226766315165649408545517481138344075817621549533229249932158242099496054525781369973937451737797398561328238389987361 : Int) * 118537524595518951406897721904610422601022653128022501057697032109185422557782851819860583942061094426987908642267123000963668657547326758121577026999549952 * 250000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G002082E0LogY * q11EdgeS005G002082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS005G002082E0LogY) * q11EdgeS005G002082E0LogP6) / ((1 : Rat) - (q11EdgeS005G002082E0LogY ^ 2))))) + ((q11EdgeS005G002082E0LogUp - q11EdgeS005G002082E0LogDown) / q11EdgeS005G002082E0LogDown)) + ((q11EdgeS005G002082E0LogK : Rat) * L2.hi)) = N3.frac (68768490800058779761473343929420056411554942653609149226766315165649408545517481138344075817621549533229249932158242099496054525781369973937451737797398561328238389987361) (56523096368560291007469998314194880772124601902018785981033817343323432234660554799967090579062030042165712662824212551576456383489287737904346955776000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (56523096368560291007469998314194880772124601902018785981033817343323432234660554799967090579062030042165712662824212551576456383489287737904346955776000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (1337714317102 : Int) * 56523096368560291007469998314194880772124601902018785981033817343323432234660554799967090579062030042165712662824212551576456383489287737904346955776000000000000000000000 ≤ (68768490799995269146987752572720952936658369153613263617822980910871815241904693540626648291026667859790019476691518772768673531766389545388615098580430682072827645294559 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (68768490799995269146987752572720952936658369153613263617822980910871815241904693540626648291026667859790019476691518772768673531766389545388615098580430682072827645294559 : Int) * 1099511627776 < ((1337714317102 : Int)+1) * 56523096368560291007469998314194880772124601902018785981033817343323432234660554799967090579062030042165712662824212551576456383489287737904346955776000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G002082E0LogY * q11EdgeS005G002082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS005G002082E0LogY) * q11EdgeS005G002082E0LogP6) / ((1 : Rat) - (q11EdgeS005G002082E0LogY ^ 2))))) + ((q11EdgeS005G002082E0LogK : Rat) * L2.lo))) = N3.frac (1337714317102) 1099511627776 := root129_rdn_cert (1337714317102 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (56523096368560291007469998314194880772124601902018785981033817343323432234660554799967090579062030042165712662824212551576456383489287737904346955776000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((1337714317104 : Int)-1) * 56523096368560291007469998314194880772124601902018785981033817343323432234660554799967090579062030042165712662824212551576456383489287737904346955776000000000000000000000 < (68768490800058779761473343929420056411554942653609149226766315165649408545517481138344075817621549533229249932158242099496054525781369973937451737797398561328238389987361 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (68768490800058779761473343929420056411554942653609149226766315165649408545517481138344075817621549533229249932158242099496054525781369973937451737797398561328238389987361 : Int) * 1099511627776 ≤ (1337714317104 : Int) * 56523096368560291007469998314194880772124601902018785981033817343323432234660554799967090579062030042165712662824212551576456383489287737904346955776000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G002082E0LogY * q11EdgeS005G002082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS005G002082E0LogY) * q11EdgeS005G002082E0LogP6) / ((1 : Rat) - (q11EdgeS005G002082E0LogY ^ 2))))) + ((q11EdgeS005G002082E0LogUp - q11EdgeS005G002082E0LogDown) / q11EdgeS005G002082E0LogDown)) + ((q11EdgeS005G002082E0LogK : Rat) * L2.hi))) = N3.frac (1337714317104) 1099511627776 := root129_rup_cert (1337714317104 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G002082E0LogPositive.lo = N3.frac (668857158551) (549755813888) := by simp only [q11EdgeS005G002082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G002082E0LogPositive.hi = N3.frac (83607144819) (68719476736) := by simp only [q11EdgeS005G002082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (1337714317102 : Int) * 549755813888 = (668857158551 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G002082E0LogY * q11EdgeS005G002082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS005G002082E0LogY) * q11EdgeS005G002082E0LogP6) / ((1 : Rat) - (q11EdgeS005G002082E0LogY ^ 2))))) + ((q11EdgeS005G002082E0LogK : Rat) * L2.lo))) = q11EdgeS005G002082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (1337714317104 : Int) * 68719476736 = (83607144819 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G002082E0LogY * q11EdgeS005G002082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS005G002082E0LogY) * q11EdgeS005G002082E0LogP6) / ((1 : Rat) - (q11EdgeS005G002082E0LogY ^ 2))))) + ((q11EdgeS005G002082E0LogUp - q11EdgeS005G002082E0LogDown) / q11EdgeS005G002082E0LogDown)) + ((q11EdgeS005G002082E0LogK : Rat) * L2.hi))) = q11EdgeS005G002082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G002082E0LogValue : QI := ⟨((668857158551 : Rat) / 549755813888), ((83607144819 : Rat) / 68719476736)⟩
theorem q11EdgeS005G002082E0LogValue_exact : logI q11EdgeS005G002082E0LogArgument = q11EdgeS005G002082E0LogValue := by
  refine q11LogI082_exact q11EdgeS005G002082E0LogArgument q11EdgeS005G002082E0LogK q11EdgeS005G002082E0LogPositive q11EdgeS005G002082E0LogValue q11EdgeS005G002082E0LogK_exact q11EdgeS005G002082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G002082E0LogArgument = N3.frac (821836750100765973400562082554317237549441) (243446618006775326481245492220636025000000) := by simp only [q11EdgeS005G002082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (243446618006775326481245492220636025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 243446618006775326481245492220636025000000 < (821836750100765973400562082554317237549441 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G002082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G002082E0LogPositive.lo = N3.frac (668857158551) (549755813888) := by simp only [q11EdgeS005G002082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G002082E0LogPositive.hi = N3.frac (83607144819) (68719476736) := by simp only [q11EdgeS005G002082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G002082E0LogValue.lo = N3.frac (668857158551) (549755813888) := by simp only [q11EdgeS005G002082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G002082E0LogValue.hi = N3.frac (83607144819) (68719476736) := by simp only [q11EdgeS005G002082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (668857158551 : Int) * 549755813888 = (668857158551 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G002082E0LogPositive.lo = q11EdgeS005G002082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (83607144819 : Int) * 68719476736 = (83607144819 : Int) * 68719476736 := by decide +kernel
  have hBridge20 : q11EdgeS005G002082E0LogPositive.hi = q11EdgeS005G002082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G002082E0AtanMagnitude : Rat := ((724828354544816321729 : Rat) / 544481961637500000000)
def q11EdgeS005G002082E0AtanReduced : Rat := ((544481961637500000000 : Rat) / 724828354544816321729)
def q11EdgeS005G002082E0AtanRatio : Rat := ((3442782915551034813 : Rat) / 4532759303091765286916)
def q11EdgeS005G002082E0AtanDown : Rat := ((417558003 : Rat) / 549755813888)
def q11EdgeS005G002082E0AtanUp : Rat := ((835116007 : Rat) / 1099511627776)
def q11EdgeS005G002082E0AtanIndex : Nat := 3
theorem q11EdgeS005G002082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G002082E0AtanArgument = q11EdgeS005G002082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS005G002082E0AtanArgument = N3.frac (724828354544816321729) (544481961637500000000) := by simp only [q11EdgeS005G002082E0AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (544481961637500000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 544481961637500000000 ≤ (724828354544816321729 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G002082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G002082E0AtanMagnitude = N3.frac (724828354544816321729) (544481961637500000000) := by simp only [q11EdgeS005G002082E0AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (544481961637500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (544481961637500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (724828354544816321729 : Int) * 544481961637500000000 = (724828354544816321729 : Int) * 544481961637500000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G002082E0AtanArgument = q11EdgeS005G002082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G002082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS005G002082E0AtanMagnitude = q11EdgeS005G002082E0AtanReduced := by
  have hBridge1 : q11EdgeS005G002082E0AtanMagnitude = N3.frac (724828354544816321729) (544481961637500000000) := by simp only [q11EdgeS005G002082E0AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (544481961637500000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 544481961637500000000 < (724828354544816321729 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G002082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (544481961637500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (724828354544816321729 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (724828354544816321729 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 544481961637500000000 * (724828354544816321729 : Int) = (544481961637500000000 : Int) * 1 * (724828354544816321729 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G002082E0AtanMagnitude) = N3.frac (544481961637500000000) (724828354544816321729) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G002082E0AtanReduced = N3.frac (544481961637500000000) (724828354544816321729) := by simp only [q11EdgeS005G002082E0AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (724828354544816321729 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (724828354544816321729 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (544481961637500000000 : Int) * 724828354544816321729 = (544481961637500000000 : Int) * 724828354544816321729 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G002082E0AtanMagnitude) = q11EdgeS005G002082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G002082E0AtanIndex_exact : atIdx q11EdgeS005G002082E0AtanReduced = q11EdgeS005G002082E0AtanIndex := by
  have hBridge1 : q11EdgeS005G002082E0AtanReduced = N3.frac (544481961637500000000) (724828354544816321729) := by simp only [q11EdgeS005G002082E0AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (724828354544816321729 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 724828354544816321729 ≤ (544481961637500000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G002082E0AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (724828354544816321729 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 724828354544816321729 ≤ (544481961637500000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G002082E0AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (724828354544816321729 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 724828354544816321729 ≤ (544481961637500000000 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G002082E0AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G002082E0AtanIndex]
theorem q11EdgeS005G002082E0AtanRatio_exact : (q11EdgeS005G002082E0AtanReduced - (q11EdgeS005G002082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS005G002082E0AtanReduced * ((q11EdgeS005G002082E0AtanIndex : Rat) / 4)) = q11EdgeS005G002082E0AtanRatio := by
  have hBridge1 : q11EdgeS005G002082E0AtanReduced = N3.frac (544481961637500000000) (724828354544816321729) := by simp only [q11EdgeS005G002082E0AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G002082E0AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G002082E0AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G002082E0AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G002082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (724828354544816321729 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2899313418179265286916 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((544481961637500000000 : Int) * 4 - (3 : Int) * 724828354544816321729) * (2899313418179265286916 : Int) = (3442782915551034813 : Int) * 724828354544816321729 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G002082E0AtanReduced - ((q11EdgeS005G002082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (3442782915551034813) (2899313418179265286916) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (724828354544816321729 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (724828354544816321729 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (544481961637500000000 : Int) * (3 : Int) * (724828354544816321729 : Int) = (408361471228125000000 : Int) * 724828354544816321729 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G002082E0AtanReduced * ((q11EdgeS005G002082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (408361471228125000000) (724828354544816321729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (724828354544816321729 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (724828354544816321729 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 724828354544816321729 + (408361471228125000000 : Int) * 1) * (724828354544816321729 : Int) = (1133189825772941321729 : Int) * 1 * 724828354544816321729 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G002082E0AtanReduced * ((q11EdgeS005G002082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1133189825772941321729) (724828354544816321729) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2899313418179265286916 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (724828354544816321729 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4532759303091765286916 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1133189825772941321729 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (3442782915551034813 : Int) * 724828354544816321729 * (4532759303091765286916 : Int) = (3442782915551034813 : Int) * 2899313418179265286916 * (1133189825772941321729 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G002082E0AtanReduced - ((q11EdgeS005G002082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G002082E0AtanReduced * ((q11EdgeS005G002082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (3442782915551034813) (4532759303091765286916) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G002082E0AtanRatio = N3.frac (3442782915551034813) (4532759303091765286916) := by simp only [q11EdgeS005G002082E0AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (4532759303091765286916 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (4532759303091765286916 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (3442782915551034813 : Int) * 4532759303091765286916 = (3442782915551034813 : Int) * 4532759303091765286916 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G002082E0AtanReduced - ((q11EdgeS005G002082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G002082E0AtanReduced * ((q11EdgeS005G002082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G002082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G002082E0AtanDown_exact : rdn q11EdgeS005G002082E0AtanRatio = q11EdgeS005G002082E0AtanDown := by
  have hBridge1 : q11EdgeS005G002082E0AtanRatio = N3.frac (3442782915551034813) (4532759303091765286916) := by simp only [q11EdgeS005G002082E0AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (4532759303091765286916 : Nat) := by decide +kernel
  have hInt3 : (835116006 : Int) * 4532759303091765286916 ≤ (3442782915551034813 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (3442782915551034813 : Int) * 1099511627776 < ((835116006 : Int)+1) * 4532759303091765286916 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G002082E0AtanRatio) = N3.frac (835116006) 1099511627776 := root129_rdn_cert (835116006 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G002082E0AtanDown = N3.frac (417558003) (549755813888) := by simp only [q11EdgeS005G002082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (835116006 : Int) * 549755813888 = (417558003 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G002082E0AtanRatio) = q11EdgeS005G002082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G002082E0AtanUp_exact : rup q11EdgeS005G002082E0AtanRatio = q11EdgeS005G002082E0AtanUp := by
  have hBridge1 : q11EdgeS005G002082E0AtanRatio = N3.frac (3442782915551034813) (4532759303091765286916) := by simp only [q11EdgeS005G002082E0AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (4532759303091765286916 : Nat) := by decide +kernel
  have hInt3 : ((835116007 : Int)-1) * 4532759303091765286916 < (3442782915551034813 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (3442782915551034813 : Int) * 1099511627776 ≤ (835116007 : Int) * 4532759303091765286916 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G002082E0AtanRatio) = N3.frac (835116007) 1099511627776 := root129_rup_cert (835116007 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G002082E0AtanUp = N3.frac (835116007) (1099511627776) := by simp only [q11EdgeS005G002082E0AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (835116007 : Int) * 1099511627776 = (835116007 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G002082E0AtanRatio) = q11EdgeS005G002082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G002082E0AtanH0 : Rat := ((970865245984629227844757002212897411085999276982244885808215332963881988881692293364469968048709965961317103698524105093 : Rat) / (385 * 2 ^ 390))
def q11EdgeS005G002082E0AtanH1 : Rat := ((3212323141343811142474870248061700858856475926412890645674781856504790384419776921966491899719049 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS005G002082E0AtanH2 : Rat := ((2125736998869309295188950598398264631510556971473913055047838768456794293 : Rat) / (385 * 2 ^ 234))
def q11EdgeS005G002082E0AtanH3 : Rat := ((1004781924826184194675386618565788001412068041975 : Rat) / (77 * 2 ^ 156))
def q11EdgeS005G002082E0AtanH4 : Rat := ((3324544434748057406309903 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G002082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G002082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G002082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G002082E0AtanP1 : Rat := ((174354685869348009 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G002082E0AtanP2 : Rat := ((30399556484599022284910290752264081 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G002082E0AtanP3 : Rat := ((5300305121439763786162713184102808888661376059564729 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G002082E0AtanP4 : Rat := ((924133034460326465826969076890448708035581653197219514488227562774561 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G002082E0AtanP5 : Rat := ((161126924924817579505637660462657069497480303382335662688379122172163594805272121199049 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G002082E0AtanP6 : Rat := ((28093234380360589136850547445528832013885228807340701294448069134742076638279033397188071962164940843441 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G002082E0AtanH6_exact : hsum (-q11EdgeS005G002082E0AtanDown ^ 2) 6 0 = q11EdgeS005G002082E0AtanH6 := by
  have hBridge1 : q11EdgeS005G002082E0AtanDown = N3.frac (417558003) (549755813888) := by simp only [q11EdgeS005G002082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (417558003 : Int) * (417558003 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (174354685869348009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G002082E0AtanDown * q11EdgeS005G002082E0AtanDown) = N3.frac (174354685869348009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082E0AtanDown ^ 2) = (q11EdgeS005G002082E0AtanDown * q11EdgeS005G002082E0AtanDown) := pow_two q11EdgeS005G002082E0AtanDown
  have hBridge8 : (q11EdgeS005G002082E0AtanDown ^ 2) = N3.frac (174354685869348009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G002082E0AtanDown ^ 2)) = N3.frac (-174354685869348009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (174354685869348009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G002082E0AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G002082E0AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G002082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G002082E0AtanH5_exact : hsum (-q11EdgeS005G002082E0AtanDown ^ 2) 5 1 = q11EdgeS005G002082E0AtanH5 := by
  have hBridge1 : q11EdgeS005G002082E0AtanDown = N3.frac (417558003) (549755813888) := by simp only [q11EdgeS005G002082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (417558003 : Int) * (417558003 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (174354685869348009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G002082E0AtanDown * q11EdgeS005G002082E0AtanDown) = N3.frac (174354685869348009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082E0AtanDown ^ 2) = (q11EdgeS005G002082E0AtanDown * q11EdgeS005G002082E0AtanDown) := pow_two q11EdgeS005G002082E0AtanDown
  have hBridge8 : (q11EdgeS005G002082E0AtanDown ^ 2) = N3.frac (174354685869348009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G002082E0AtanDown ^ 2)) = N3.frac (-174354685869348009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (174354685869348009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G002082E0AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G002082E0AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G002082E0AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G002082E0AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-174354685869348009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G002082E0AtanDown ^ 2)) * q11EdgeS005G002082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G002082E0AtanDown ^ 2)) * q11EdgeS005G002082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G002082E0AtanDown ^ 2)) * q11EdgeS005G002082E0AtanH6)) = q11EdgeS005G002082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G002082E0AtanDown ^ 2) 5 0 q11EdgeS005G002082E0AtanH6 q11EdgeS005G002082E0AtanH5 q11EdgeS005G002082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_1c2ff26f0bb5f114 : q11EdgeS005G002082E0AtanH4 = N3.frac (3324544434748057406309903) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G002082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082E0AtanH4_exact : hsum (-q11EdgeS005G002082E0AtanDown ^ 2) 4 2 = q11EdgeS005G002082E0AtanH4 := by
  have hBridge1 : q11EdgeS005G002082E0AtanDown = N3.frac (417558003) (549755813888) := by simp only [q11EdgeS005G002082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (417558003 : Int) * (417558003 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (174354685869348009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G002082E0AtanDown * q11EdgeS005G002082E0AtanDown) = N3.frac (174354685869348009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082E0AtanDown ^ 2) = (q11EdgeS005G002082E0AtanDown * q11EdgeS005G002082E0AtanDown) := pow_two q11EdgeS005G002082E0AtanDown
  have hBridge8 : (q11EdgeS005G002082E0AtanDown ^ 2) = N3.frac (174354685869348009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G002082E0AtanDown ^ 2)) = N3.frac (-174354685869348009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (174354685869348009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G002082E0AtanH4 = N3.frac (3324544434748057406309903) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_1c2ff26f0bb5f114
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G002082E0AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G002082E0AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-174354685869348009 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-174354685869348009 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G002082E0AtanDown ^ 2)) * q11EdgeS005G002082E0AtanH5) = N3.frac (-174354685869348009) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-174354685869348009 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3324544434748057406309903 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G002082E0AtanDown ^ 2)) * q11EdgeS005G002082E0AtanH5)) = N3.frac (3324544434748057406309903) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3324544434748057406309903 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3324544434748057406309903 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G002082E0AtanDown ^ 2)) * q11EdgeS005G002082E0AtanH5)) = q11EdgeS005G002082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G002082E0AtanDown ^ 2) 4 1 q11EdgeS005G002082E0AtanH5 q11EdgeS005G002082E0AtanH4 q11EdgeS005G002082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_842ad20d7510183c : q11EdgeS005G002082E0AtanH3 = N3.frac (1004781924826184194675386618565788001412068041975) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G002082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082E0AtanH3_exact : hsum (-q11EdgeS005G002082E0AtanDown ^ 2) 3 3 = q11EdgeS005G002082E0AtanH3 := by
  have hBridge1 : q11EdgeS005G002082E0AtanDown = N3.frac (417558003) (549755813888) := by simp only [q11EdgeS005G002082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (417558003 : Int) * (417558003 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (174354685869348009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G002082E0AtanDown * q11EdgeS005G002082E0AtanDown) = N3.frac (174354685869348009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082E0AtanDown ^ 2) = (q11EdgeS005G002082E0AtanDown * q11EdgeS005G002082E0AtanDown) := pow_two q11EdgeS005G002082E0AtanDown
  have hBridge8 : (q11EdgeS005G002082E0AtanDown ^ 2) = N3.frac (174354685869348009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G002082E0AtanDown ^ 2)) = N3.frac (-174354685869348009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (174354685869348009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G002082E0AtanH3 = N3.frac (1004781924826184194675386618565788001412068041975) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_842ad20d7510183c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G002082E0AtanH4 = N3.frac (3324544434748057406309903) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_1c2ff26f0bb5f114
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-174354685869348009 : Int) * (3324544434748057406309903 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-64405544508798520957703808082085912225903 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G002082E0AtanDown ^ 2)) * q11EdgeS005G002082E0AtanH4) = N3.frac (-64405544508798520957703808082085912225903) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-64405544508798520957703808082085912225903 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1004781924826184194675386618565788001412068041975 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G002082E0AtanDown ^ 2)) * q11EdgeS005G002082E0AtanH4)) = N3.frac (1004781924826184194675386618565788001412068041975) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1004781924826184194675386618565788001412068041975 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1004781924826184194675386618565788001412068041975 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G002082E0AtanDown ^ 2)) * q11EdgeS005G002082E0AtanH4)) = q11EdgeS005G002082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G002082E0AtanDown ^ 2) 3 2 q11EdgeS005G002082E0AtanH4 q11EdgeS005G002082E0AtanH3 q11EdgeS005G002082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_fb5bbde4df7b1a31 : q11EdgeS005G002082E0AtanH2 = N3.frac (2125736998869309295188950598398264631510556971473913055047838768456794293) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G002082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082E0AtanH2_exact : hsum (-q11EdgeS005G002082E0AtanDown ^ 2) 2 4 = q11EdgeS005G002082E0AtanH2 := by
  have hBridge1 : q11EdgeS005G002082E0AtanDown = N3.frac (417558003) (549755813888) := by simp only [q11EdgeS005G002082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (417558003 : Int) * (417558003 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (174354685869348009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G002082E0AtanDown * q11EdgeS005G002082E0AtanDown) = N3.frac (174354685869348009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082E0AtanDown ^ 2) = (q11EdgeS005G002082E0AtanDown * q11EdgeS005G002082E0AtanDown) := pow_two q11EdgeS005G002082E0AtanDown
  have hBridge8 : (q11EdgeS005G002082E0AtanDown ^ 2) = N3.frac (174354685869348009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G002082E0AtanDown ^ 2)) = N3.frac (-174354685869348009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (174354685869348009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G002082E0AtanH2 = N3.frac (2125736998869309295188950598398264631510556971473913055047838768456794293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_fb5bbde4df7b1a31
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G002082E0AtanH3 = N3.frac (1004781924826184194675386618565788001412068041975) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_842ad20d7510183c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-174354685869348009 : Int) * (1004781924826184194675386618565788001412068041975 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-175188436870268190841436611841568876918390913200788443738494677775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G002082E0AtanDown ^ 2)) * q11EdgeS005G002082E0AtanH3) = N3.frac (-175188436870268190841436611841568876918390913200788443738494677775) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-175188436870268190841436611841568876918390913200788443738494677775 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2125736998869309295188950598398264631510556971473913055047838768456794293 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G002082E0AtanDown ^ 2)) * q11EdgeS005G002082E0AtanH3)) = N3.frac (2125736998869309295188950598398264631510556971473913055047838768456794293) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2125736998869309295188950598398264631510556971473913055047838768456794293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2125736998869309295188950598398264631510556971473913055047838768456794293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G002082E0AtanDown ^ 2)) * q11EdgeS005G002082E0AtanH3)) = q11EdgeS005G002082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G002082E0AtanDown ^ 2) 2 3 q11EdgeS005G002082E0AtanH3 q11EdgeS005G002082E0AtanH2 q11EdgeS005G002082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d0d67383315915b3 : q11EdgeS005G002082E0AtanH1 = N3.frac (3212323141343811142474870248061700858856475926412890645674781856504790384419776921966491899719049) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G002082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082E0AtanH1_exact : hsum (-q11EdgeS005G002082E0AtanDown ^ 2) 1 5 = q11EdgeS005G002082E0AtanH1 := by
  have hBridge1 : q11EdgeS005G002082E0AtanDown = N3.frac (417558003) (549755813888) := by simp only [q11EdgeS005G002082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (417558003 : Int) * (417558003 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (174354685869348009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G002082E0AtanDown * q11EdgeS005G002082E0AtanDown) = N3.frac (174354685869348009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082E0AtanDown ^ 2) = (q11EdgeS005G002082E0AtanDown * q11EdgeS005G002082E0AtanDown) := pow_two q11EdgeS005G002082E0AtanDown
  have hBridge8 : (q11EdgeS005G002082E0AtanDown ^ 2) = N3.frac (174354685869348009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G002082E0AtanDown ^ 2)) = N3.frac (-174354685869348009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (174354685869348009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G002082E0AtanH1 = N3.frac (3212323141343811142474870248061700858856475926412890645674781856504790384419776921966491899719049) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d0d67383315915b3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G002082E0AtanH2 = N3.frac (2125736998869309295188950598398264631510556971473913055047838768456794293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_fb5bbde4df7b1a31
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-174354685869348009 : Int) * (2125736998869309295188950598398264631510556971473913055047838768456794293 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-370632206678709005954910784041998415890554181394709462062169698250018338176738826142112637 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G002082E0AtanDown ^ 2)) * q11EdgeS005G002082E0AtanH2) = N3.frac (-370632206678709005954910784041998415890554181394709462062169698250018338176738826142112637) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-370632206678709005954910784041998415890554181394709462062169698250018338176738826142112637 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3212323141343811142474870248061700858856475926412890645674781856504790384419776921966491899719049 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G002082E0AtanDown ^ 2)) * q11EdgeS005G002082E0AtanH2)) = N3.frac (3212323141343811142474870248061700858856475926412890645674781856504790384419776921966491899719049) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3212323141343811142474870248061700858856475926412890645674781856504790384419776921966491899719049 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3212323141343811142474870248061700858856475926412890645674781856504790384419776921966491899719049 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G002082E0AtanDown ^ 2)) * q11EdgeS005G002082E0AtanH2)) = q11EdgeS005G002082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G002082E0AtanDown ^ 2) 1 4 q11EdgeS005G002082E0AtanH2 q11EdgeS005G002082E0AtanH1 q11EdgeS005G002082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b5fe88f99ba2c4db : q11EdgeS005G002082E0AtanH0 = N3.frac (970865245984629227844757002212897411085999276982244885808215332963881988881692293364469968048709965961317103698524105093) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G002082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082E0AtanH0_exact : hsum (-q11EdgeS005G002082E0AtanDown ^ 2) 0 6 = q11EdgeS005G002082E0AtanH0 := by
  have hBridge1 : q11EdgeS005G002082E0AtanDown = N3.frac (417558003) (549755813888) := by simp only [q11EdgeS005G002082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (417558003 : Int) * (417558003 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (174354685869348009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G002082E0AtanDown * q11EdgeS005G002082E0AtanDown) = N3.frac (174354685869348009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082E0AtanDown ^ 2) = (q11EdgeS005G002082E0AtanDown * q11EdgeS005G002082E0AtanDown) := pow_two q11EdgeS005G002082E0AtanDown
  have hBridge8 : (q11EdgeS005G002082E0AtanDown ^ 2) = N3.frac (174354685869348009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G002082E0AtanDown ^ 2)) = N3.frac (-174354685869348009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (174354685869348009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G002082E0AtanH0 = N3.frac (970865245984629227844757002212897411085999276982244885808215332963881988881692293364469968048709965961317103698524105093) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b5fe88f99ba2c4db
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G002082E0AtanH1 = N3.frac (3212323141343811142474870248061700858856475926412890645674781856504790384419776921966491899719049) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d0d67383315915b3
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-174354685869348009 : Int) * (3212323141343811142474870248061700858856475926412890645674781856504790384419776921966491899719049 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-186694530739945798545854641233071165498642023720090030616516732595567998976100777552471654355428158209982635841147 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G002082E0AtanDown ^ 2)) * q11EdgeS005G002082E0AtanH1) = N3.frac (-186694530739945798545854641233071165498642023720090030616516732595567998976100777552471654355428158209982635841147) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-186694530739945798545854641233071165498642023720090030616516732595567998976100777552471654355428158209982635841147 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (970865245984629227844757002212897411085999276982244885808215332963881988881692293364469968048709965961317103698524105093 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G002082E0AtanDown ^ 2)) * q11EdgeS005G002082E0AtanH1)) = N3.frac (970865245984629227844757002212897411085999276982244885808215332963881988881692293364469968048709965961317103698524105093) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (970865245984629227844757002212897411085999276982244885808215332963881988881692293364469968048709965961317103698524105093 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (970865245984629227844757002212897411085999276982244885808215332963881988881692293364469968048709965961317103698524105093 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G002082E0AtanDown ^ 2)) * q11EdgeS005G002082E0AtanH1)) = q11EdgeS005G002082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G002082E0AtanDown ^ 2) 0 5 q11EdgeS005G002082E0AtanH1 q11EdgeS005G002082E0AtanH0 q11EdgeS005G002082E0AtanH1_exact hBridge33
theorem q11EdgeS005G002082E0AtanP0_exact : (q11EdgeS005G002082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G002082E0AtanP0 := by
  have hBridge1 : q11EdgeS005G002082E0AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G002082E0AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G002082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b36cb018a9a70f17 : q11EdgeS005G002082E0AtanP1 = N3.frac (174354685869348009) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G002082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082E0AtanP1_exact : (q11EdgeS005G002082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G002082E0AtanP1 := by
  have hBridge1 : q11EdgeS005G002082E0AtanP1 = N3.frac (174354685869348009) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b36cb018a9a70f17
  have hBridge2 : q11EdgeS005G002082E0AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G002082E0AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G002082E0AtanDown = N3.frac (417558003) (549755813888) := by simp only [q11EdgeS005G002082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (417558003 : Int) * (417558003 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (174354685869348009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G002082E0AtanDown * q11EdgeS005G002082E0AtanDown) = N3.frac (174354685869348009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082E0AtanDown ^ 2) = (q11EdgeS005G002082E0AtanDown * q11EdgeS005G002082E0AtanDown) := pow_two q11EdgeS005G002082E0AtanDown
  have hBridge10 : (q11EdgeS005G002082E0AtanDown ^ 2) = N3.frac (174354685869348009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (174354685869348009 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (174354685869348009 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G002082E0AtanP0 * (q11EdgeS005G002082E0AtanDown ^ 2)) = N3.frac (174354685869348009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (174354685869348009 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (174354685869348009 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G002082E0AtanP0 * (q11EdgeS005G002082E0AtanDown ^ 2)) = q11EdgeS005G002082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082E0AtanDown ^ 2) 0 q11EdgeS005G002082E0AtanP0 q11EdgeS005G002082E0AtanP1 q11EdgeS005G002082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_2063187e7290171d : q11EdgeS005G002082E0AtanP2 = N3.frac (30399556484599022284910290752264081) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G002082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082E0AtanP2_exact : (q11EdgeS005G002082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G002082E0AtanP2 := by
  have hBridge1 : q11EdgeS005G002082E0AtanP2 = N3.frac (30399556484599022284910290752264081) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2063187e7290171d
  have hBridge2 : q11EdgeS005G002082E0AtanP1 = N3.frac (174354685869348009) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b36cb018a9a70f17
  have hBridge3 : q11EdgeS005G002082E0AtanDown = N3.frac (417558003) (549755813888) := by simp only [q11EdgeS005G002082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (417558003 : Int) * (417558003 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (174354685869348009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G002082E0AtanDown * q11EdgeS005G002082E0AtanDown) = N3.frac (174354685869348009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082E0AtanDown ^ 2) = (q11EdgeS005G002082E0AtanDown * q11EdgeS005G002082E0AtanDown) := pow_two q11EdgeS005G002082E0AtanDown
  have hBridge10 : (q11EdgeS005G002082E0AtanDown ^ 2) = N3.frac (174354685869348009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (174354685869348009 : Int) * (174354685869348009 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (30399556484599022284910290752264081 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G002082E0AtanP1 * (q11EdgeS005G002082E0AtanDown ^ 2)) = N3.frac (30399556484599022284910290752264081) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (30399556484599022284910290752264081 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (30399556484599022284910290752264081 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G002082E0AtanP1 * (q11EdgeS005G002082E0AtanDown ^ 2)) = q11EdgeS005G002082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082E0AtanDown ^ 2) 1 q11EdgeS005G002082E0AtanP1 q11EdgeS005G002082E0AtanP2 q11EdgeS005G002082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_13e52ce254e87fd4 : q11EdgeS005G002082E0AtanP3 = N3.frac (5300305121439763786162713184102808888661376059564729) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G002082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082E0AtanP3_exact : (q11EdgeS005G002082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G002082E0AtanP3 := by
  have hBridge1 : q11EdgeS005G002082E0AtanP3 = N3.frac (5300305121439763786162713184102808888661376059564729) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_13e52ce254e87fd4
  have hBridge2 : q11EdgeS005G002082E0AtanP2 = N3.frac (30399556484599022284910290752264081) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2063187e7290171d
  have hBridge3 : q11EdgeS005G002082E0AtanDown = N3.frac (417558003) (549755813888) := by simp only [q11EdgeS005G002082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (417558003 : Int) * (417558003 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (174354685869348009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G002082E0AtanDown * q11EdgeS005G002082E0AtanDown) = N3.frac (174354685869348009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082E0AtanDown ^ 2) = (q11EdgeS005G002082E0AtanDown * q11EdgeS005G002082E0AtanDown) := pow_two q11EdgeS005G002082E0AtanDown
  have hBridge10 : (q11EdgeS005G002082E0AtanDown ^ 2) = N3.frac (174354685869348009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (30399556484599022284910290752264081 : Int) * (174354685869348009 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (5300305121439763786162713184102808888661376059564729 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G002082E0AtanP2 * (q11EdgeS005G002082E0AtanDown ^ 2)) = N3.frac (5300305121439763786162713184102808888661376059564729) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5300305121439763786162713184102808888661376059564729 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (5300305121439763786162713184102808888661376059564729 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G002082E0AtanP2 * (q11EdgeS005G002082E0AtanDown ^ 2)) = q11EdgeS005G002082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082E0AtanDown ^ 2) 2 q11EdgeS005G002082E0AtanP2 q11EdgeS005G002082E0AtanP3 q11EdgeS005G002082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_3b2ba645f8fb870a : q11EdgeS005G002082E0AtanP4 = N3.frac (924133034460326465826969076890448708035581653197219514488227562774561) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G002082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082E0AtanP4_exact : (q11EdgeS005G002082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G002082E0AtanP4 := by
  have hBridge1 : q11EdgeS005G002082E0AtanP4 = N3.frac (924133034460326465826969076890448708035581653197219514488227562774561) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_3b2ba645f8fb870a
  have hBridge2 : q11EdgeS005G002082E0AtanP3 = N3.frac (5300305121439763786162713184102808888661376059564729) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_13e52ce254e87fd4
  have hBridge3 : q11EdgeS005G002082E0AtanDown = N3.frac (417558003) (549755813888) := by simp only [q11EdgeS005G002082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (417558003 : Int) * (417558003 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (174354685869348009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G002082E0AtanDown * q11EdgeS005G002082E0AtanDown) = N3.frac (174354685869348009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082E0AtanDown ^ 2) = (q11EdgeS005G002082E0AtanDown * q11EdgeS005G002082E0AtanDown) := pow_two q11EdgeS005G002082E0AtanDown
  have hBridge10 : (q11EdgeS005G002082E0AtanDown ^ 2) = N3.frac (174354685869348009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5300305121439763786162713184102808888661376059564729 : Int) * (174354685869348009 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (924133034460326465826969076890448708035581653197219514488227562774561 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G002082E0AtanP3 * (q11EdgeS005G002082E0AtanDown ^ 2)) = N3.frac (924133034460326465826969076890448708035581653197219514488227562774561) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (924133034460326465826969076890448708035581653197219514488227562774561 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (924133034460326465826969076890448708035581653197219514488227562774561 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G002082E0AtanP3 * (q11EdgeS005G002082E0AtanDown ^ 2)) = q11EdgeS005G002082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082E0AtanDown ^ 2) 3 q11EdgeS005G002082E0AtanP3 q11EdgeS005G002082E0AtanP4 q11EdgeS005G002082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d1dfb56d58aaa4e9 : q11EdgeS005G002082E0AtanP5 = N3.frac (161126924924817579505637660462657069497480303382335662688379122172163594805272121199049) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G002082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082E0AtanP5_exact : (q11EdgeS005G002082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G002082E0AtanP5 := by
  have hBridge1 : q11EdgeS005G002082E0AtanP5 = N3.frac (161126924924817579505637660462657069497480303382335662688379122172163594805272121199049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d1dfb56d58aaa4e9
  have hBridge2 : q11EdgeS005G002082E0AtanP4 = N3.frac (924133034460326465826969076890448708035581653197219514488227562774561) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_3b2ba645f8fb870a
  have hBridge3 : q11EdgeS005G002082E0AtanDown = N3.frac (417558003) (549755813888) := by simp only [q11EdgeS005G002082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (417558003 : Int) * (417558003 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (174354685869348009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G002082E0AtanDown * q11EdgeS005G002082E0AtanDown) = N3.frac (174354685869348009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082E0AtanDown ^ 2) = (q11EdgeS005G002082E0AtanDown * q11EdgeS005G002082E0AtanDown) := pow_two q11EdgeS005G002082E0AtanDown
  have hBridge10 : (q11EdgeS005G002082E0AtanDown ^ 2) = N3.frac (174354685869348009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (924133034460326465826969076890448708035581653197219514488227562774561 : Int) * (174354685869348009 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (161126924924817579505637660462657069497480303382335662688379122172163594805272121199049 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G002082E0AtanP4 * (q11EdgeS005G002082E0AtanDown ^ 2)) = N3.frac (161126924924817579505637660462657069497480303382335662688379122172163594805272121199049) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (161126924924817579505637660462657069497480303382335662688379122172163594805272121199049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (161126924924817579505637660462657069497480303382335662688379122172163594805272121199049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G002082E0AtanP4 * (q11EdgeS005G002082E0AtanDown ^ 2)) = q11EdgeS005G002082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082E0AtanDown ^ 2) 4 q11EdgeS005G002082E0AtanP4 q11EdgeS005G002082E0AtanP5 q11EdgeS005G002082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f3963aed64ccecf1 : q11EdgeS005G002082E0AtanP6 = N3.frac (28093234380360589136850547445528832013885228807340701294448069134742076638279033397188071962164940843441) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G002082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082E0AtanP6_exact : (q11EdgeS005G002082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G002082E0AtanP6 := by
  have hBridge1 : q11EdgeS005G002082E0AtanP6 = N3.frac (28093234380360589136850547445528832013885228807340701294448069134742076638279033397188071962164940843441) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f3963aed64ccecf1
  have hBridge2 : q11EdgeS005G002082E0AtanP5 = N3.frac (161126924924817579505637660462657069497480303382335662688379122172163594805272121199049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d1dfb56d58aaa4e9
  have hBridge3 : q11EdgeS005G002082E0AtanDown = N3.frac (417558003) (549755813888) := by simp only [q11EdgeS005G002082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (417558003 : Int) * (417558003 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (174354685869348009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G002082E0AtanDown * q11EdgeS005G002082E0AtanDown) = N3.frac (174354685869348009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082E0AtanDown ^ 2) = (q11EdgeS005G002082E0AtanDown * q11EdgeS005G002082E0AtanDown) := pow_two q11EdgeS005G002082E0AtanDown
  have hBridge10 : (q11EdgeS005G002082E0AtanDown ^ 2) = N3.frac (174354685869348009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (161126924924817579505637660462657069497480303382335662688379122172163594805272121199049 : Int) * (174354685869348009 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (28093234380360589136850547445528832013885228807340701294448069134742076638279033397188071962164940843441 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G002082E0AtanP5 * (q11EdgeS005G002082E0AtanDown ^ 2)) = N3.frac (28093234380360589136850547445528832013885228807340701294448069134742076638279033397188071962164940843441) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (28093234380360589136850547445528832013885228807340701294448069134742076638279033397188071962164940843441 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (28093234380360589136850547445528832013885228807340701294448069134742076638279033397188071962164940843441 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G002082E0AtanP5 * (q11EdgeS005G002082E0AtanDown ^ 2)) = q11EdgeS005G002082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082E0AtanDown ^ 2) 5 q11EdgeS005G002082E0AtanP5 q11EdgeS005G002082E0AtanP6 q11EdgeS005G002082E0AtanP5_exact hBridge19
def q11EdgeS005G002082E0AtanSeries : QI := ⟨((1592790955464682187007782168964123554005806848781000143897866584906305855087537488966464319328028289332270885110420877669428753338657002773275449525668733 : Rat) / (5005 * 2 ^ 507)), ((1592790957371951656530675371852904576367719913154714980781902646298184895683845735451115423633672290649376141145017402451015814231059284689188645852542083 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS005G002082E0AtanShifted : QI := ⟨((128846780520526047353980903520748237164558192146984716685805148281890305830440516985989160386503345040398674647939693174237471377327551725987847894978674585829747258863853 : Rat) / (477313995361328125 * 2 ^ 507)), ((128846780520707938744935870844235649173794257335559445456801252104767131932442745153383966128732266425988038071094739996214965722631266703806075485497666949588376522542867 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS005G002082E0AtanPositive : QI := ⟨((185299445858150797826963117706456061667805037558265513281911073289555474868022500785860363674054834152987070788468154621979332447124214190930032532875474111385540031983853 : Rat) / (477313995361328125 * 2 ^ 507)), ((185299445858332689218918043525580692308597255971487589083964568069490744529067934110562368491662502862013370662556499192158742555004738138194130018964056098693480164839187 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS005G002082E0AtanValue : QI := ⟨((1018736758727 : Rat) / 1099511627776), ((1018736758729 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_d809fdaa37ade60a : q11EdgeS005G002082E0AtanSeries.lo = N3.frac (1592790955464682187007782168964123554005806848781000143897866584906305855087537488966464319328028289332270885110420877669428753338657002773275449525668733) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G002082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_59ac25c4003d30a0 : q11EdgeS005G002082E0AtanSeries.hi = N3.frac (1592790957371951656530675371852904576367719913154714980781902646298184895683845735451115423633672290649376141145017402451015814231059284689188645852542083) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G002082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082E0AtanSeries_exact : atser q11EdgeS005G002082E0AtanRatio = q11EdgeS005G002082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G002082E0AtanRatio q11EdgeS005G002082E0AtanDown q11EdgeS005G002082E0AtanUp q11EdgeS005G002082E0AtanH0 q11EdgeS005G002082E0AtanP6 q11EdgeS005G002082E0AtanSeries
    q11EdgeS005G002082E0AtanDown_exact q11EdgeS005G002082E0AtanUp_exact q11EdgeS005G002082E0AtanH0_exact q11EdgeS005G002082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G002082E0AtanDown = N3.frac (417558003) (549755813888) := by simp only [q11EdgeS005G002082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G002082E0AtanUp = N3.frac (835116007) (1099511627776) := by simp only [q11EdgeS005G002082E0AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G002082E0AtanH0 = N3.frac (970865245984629227844757002212897411085999276982244885808215332963881988881692293364469968048709965961317103698524105093) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b5fe88f99ba2c4db
  have hBridge7 : q11EdgeS005G002082E0AtanP6 = N3.frac (28093234380360589136850547445528832013885228807340701294448069134742076638279033397188071962164940843441) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f3963aed64ccecf1
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 549755813888 ≤ (417558003 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G002082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (417558003 : Int) * (970865245984629227844757002212897411085999276982244885808215332963881988881692293364469968048709965961317103698524105093 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (405392553295445549074288727864284023816939919356150040975041435426378634405107637277758231011893140113005545070099639369995209279 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G002082E0AtanDown * q11EdgeS005G002082E0AtanH0) = N3.frac (405392553295445549074288727864284023816939919356150040975041435426378634405107637277758231011893140113005545070099639369995209279) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (417558003 : Int) * (28093234380360589136850547445528832013885228807340701294448069134742076638279033397188071962164940843441 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (11730554845674310019886808300811770374640384411991254973129250735108839441152746542100157143941884255200359608323 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G002082E0AtanDown * q11EdgeS005G002082E0AtanP6) = N3.frac (11730554845674310019886808300811770374640384411991254973129250735108839441152746542100157143941884255200359608323) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11730554845674310019886808300811770374640384411991254973129250735108839441152746542100157143941884255200359608323 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (11730554845674310019886808300811770374640384411991254973129250735108839441152746542100157143941884255200359608323 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G002082E0AtanDown * q11EdgeS005G002082E0AtanP6) / (13 : Rat)) = N3.frac (11730554845674310019886808300811770374640384411991254973129250735108839441152746542100157143941884255200359608323) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((405392553295445549074288727864284023816939919356150040975041435426378634405107637277758231011893140113005545070099639369995209279 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (11730554845674310019886808300811770374640384411991254973129250735108839441152746542100157143941884255200359608323 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (1592790955464682187007782168964123554005806848781000143897866584906305855087537488966464319328028289332270885110420877669428753338657002773275449525668733 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G002082E0AtanDown * q11EdgeS005G002082E0AtanH0) - ((q11EdgeS005G002082E0AtanDown * q11EdgeS005G002082E0AtanP6) / (13 : Rat))) = N3.frac (1592790955464682187007782168964123554005806848781000143897866584906305855087537488966464319328028289332270885110420877669428753338657002773275449525668733) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((405392553295445549074288727864284023816939919356150040975041435426378634405107637277758231011893140113005545070099639369995209279 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (11730554845674310019886808300811770374640384411991254973129250735108839441152746542100157143941884255200359608323 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (1592790955464682187007782168964123554014839376012169362613179427297930918276010584963697585657337812398304691480108492506845874339492253649779726424077443 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G002082E0AtanDown * q11EdgeS005G002082E0AtanH0) + ((q11EdgeS005G002082E0AtanDown * q11EdgeS005G002082E0AtanP6) / (13 : Rat))) = N3.frac (1592790955464682187007782168964123554014839376012169362613179427297930918276010584963697585657337812398304691480108492506845874339492253649779726424077443) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((835116007 : Int) * 549755813888 - (417558003 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge43 : (q11EdgeS005G002082E0AtanUp - q11EdgeS005G002082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((1592790955464682187007782168964123554014839376012169362613179427297930918276010584963697585657337812398304691480108492506845874339492253649779726424077443 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (1592790957371951656530675371852904576367719913154714980781902646298184895683845735451115423633672290649376141145017402451015814231059284689188645852542083 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G002082E0AtanDown * q11EdgeS005G002082E0AtanH0) + ((q11EdgeS005G002082E0AtanDown * q11EdgeS005G002082E0AtanP6) / (13 : Rat))) + (q11EdgeS005G002082E0AtanUp - q11EdgeS005G002082E0AtanDown)) = N3.frac (1592790957371951656530675371852904576367719913154714980781902646298184895683845735451115423633672290649376141145017402451015814231059284689188645852542083) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G002082E0AtanSeries.lo = N3.frac (1592790955464682187007782168964123554005806848781000143897866584906305855087537488966464319328028289332270885110420877669428753338657002773275449525668733) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d809fdaa37ade60a
  have hBridge52 : q11EdgeS005G002082E0AtanSeries.hi = N3.frac (1592790957371951656530675371852904576367719913154714980781902646298184895683845735451115423633672290649376141145017402451015814231059284689188645852542083) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_59ac25c4003d30a0
  have hInt53 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (1592790955464682187007782168964123554005806848781000143897866584906305855087537488966464319328028289332270885110420877669428753338657002773275449525668733 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (1592790955464682187007782168964123554005806848781000143897866584906305855087537488966464319328028289332270885110420877669428753338657002773275449525668733 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G002082E0AtanDown * q11EdgeS005G002082E0AtanH0) - ((q11EdgeS005G002082E0AtanDown * q11EdgeS005G002082E0AtanP6) / (13 : Rat))) = q11EdgeS005G002082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (1592790957371951656530675371852904576367719913154714980781902646298184895683845735451115423633672290649376141145017402451015814231059284689188645852542083 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (1592790957371951656530675371852904576367719913154714980781902646298184895683845735451115423633672290649376141145017402451015814231059284689188645852542083 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G002082E0AtanDown * q11EdgeS005G002082E0AtanH0) + ((q11EdgeS005G002082E0AtanDown * q11EdgeS005G002082E0AtanP6) / (13 : Rat))) + (q11EdgeS005G002082E0AtanUp - q11EdgeS005G002082E0AtanDown)) = q11EdgeS005G002082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_0b47f05fb77dc728 : q11EdgeS005G002082E0AtanShifted.lo = N3.frac (128846780520526047353980903520748237164558192146984716685805148281890305830440516985989160386503345040398674647939693174237471377327551725987847894978674585829747258863853) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G002082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_54d5299dd0cb5de1 : q11EdgeS005G002082E0AtanShifted.hi = N3.frac (128846780520707938744935870844235649173794257335559445456801252104767131932442745153383966128732266425988038071094739996214965722631266703806075485497666949588376522542867) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G002082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082E0AtanShifted_exact : atanS q11EdgeS005G002082E0AtanReduced = q11EdgeS005G002082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G002082E0AtanReduced q11EdgeS005G002082E0AtanRatio q11EdgeS005G002082E0AtanIndex q11EdgeS005G002082E0AtanSeries q11EdgeS005G002082E0AtanShifted
    q11EdgeS005G002082E0AtanIndex_exact q11EdgeS005G002082E0AtanRatio_exact q11EdgeS005G002082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G002082E0AtanSeries.lo = N3.frac (1592790955464682187007782168964123554005806848781000143897866584906305855087537488966464319328028289332270885110420877669428753338657002773275449525668733) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d809fdaa37ade60a
  have hBridge9 : q11EdgeS005G002082E0AtanSeries.hi = N3.frac (1592790957371951656530675371852904576367719913154714980781902646298184895683845735451115423633672290649376141145017402451015814231059284689188645852542083) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_59ac25c4003d30a0
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((643501108793284386802 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (1592790955464682187007782168964123554005806848781000143897866584906305855087537488966464319328028289332270885110420877669428753338657002773275449525668733 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (128846780520526047353980903520748237164558192146984716685805148281890305830440516985989160386503345040398674647939693174237471377327551725987847894978674585829747258863853 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G002082E0AtanSeries.lo) = N3.frac (128846780520526047353980903520748237164558192146984716685805148281890305830440516985989160386503345040398674647939693174237471377327551725987847894978674585829747258863853) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((643501108793284386803 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (1592790957371951656530675371852904576367719913154714980781902646298184895683845735451115423633672290649376141145017402451015814231059284689188645852542083 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (128846780520707938744935870844235649173794257335559445456801252104767131932442745153383966128732266425988038071094739996214965722631266703806075485497666949588376522542867 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G002082E0AtanSeries.hi) = N3.frac (128846780520707938744935870844235649173794257335559445456801252104767131932442745153383966128732266425988038071094739996214965722631266703806075485497666949588376522542867) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G002082E0AtanShifted.lo = N3.frac (128846780520526047353980903520748237164558192146984716685805148281890305830440516985989160386503345040398674647939693174237471377327551725987847894978674585829747258863853) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0b47f05fb77dc728
  have hBridge21 : q11EdgeS005G002082E0AtanShifted.hi = N3.frac (128846780520707938744935870844235649173794257335559445456801252104767131932442745153383966128732266425988038071094739996214965722631266703806075485497666949588376522542867) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_54d5299dd0cb5de1
  have hInt22 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (128846780520526047353980903520748237164558192146984716685805148281890305830440516985989160386503345040398674647939693174237471377327551725987847894978674585829747258863853 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (128846780520526047353980903520748237164558192146984716685805148281890305830440516985989160386503345040398674647939693174237471377327551725987847894978674585829747258863853 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G002082E0AtanSeries.lo) = q11EdgeS005G002082E0AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (128846780520707938744935870844235649173794257335559445456801252104767131932442745153383966128732266425988038071094739996214965722631266703806075485497666949588376522542867 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (128846780520707938744935870844235649173794257335559445456801252104767131932442745153383966128732266425988038071094739996214965722631266703806075485497666949588376522542867 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G002082E0AtanSeries.hi) = q11EdgeS005G002082E0AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G002082E0AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_a4b95c52199e1b6b : q11EdgeS005G002082E0AtanPositive.lo = N3.frac (185299445858150797826963117706456061667805037558265513281911073289555474868022500785860363674054834152987070788468154621979332447124214190930032532875474111385540031983853) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G002082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_da01d03e1315ca0b : q11EdgeS005G002082E0AtanPositive.hi = N3.frac (185299445858332689218918043525580692308597255971487589083964568069490744529067934110562368491662502862013370662556499192158742555004738138194130018964056098693480164839187) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G002082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082E0AtanPositive_exact : atanP q11EdgeS005G002082E0AtanMagnitude = q11EdgeS005G002082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G002082E0AtanMagnitude q11EdgeS005G002082E0AtanReduced q11EdgeS005G002082E0AtanShifted q11EdgeS005G002082E0AtanPositive
    q11EdgeS005G002082E0AtanReduced_exact q11EdgeS005G002082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G002082E0AtanMagnitude = N3.frac (724828354544816321729) (544481961637500000000) := by simp only [q11EdgeS005G002082E0AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (544481961637500000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 544481961637500000000 < (724828354544816321729 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G002082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G002082E0AtanShifted.lo = N3.frac (128846780520526047353980903520748237164558192146984716685805148281890305830440516985989160386503345040398674647939693174237471377327551725987847894978674585829747258863853) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0b47f05fb77dc728
  have hBridge24 : q11EdgeS005G002082E0AtanShifted.hi = N3.frac (128846780520707938744935870844235649173794257335559445456801252104767131932442745153383966128732266425988038071094739996214965722631266703806075485497666949588376522542867) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_54d5299dd0cb5de1
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (128846780520707938744935870844235649173794257335559445456801252104767131932442745153383966128732266425988038071094739996214965722631266703806075485497666949588376522542867 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (185299445858150797826963117706456061667805037558265513281911073289555474868022500785860363674054834152987070788468154621979332447124214190930032532875474111385540031983853 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G002082E0AtanShifted.hi) = N3.frac (185299445858150797826963117706456061667805037558265513281911073289555474868022500785860363674054834152987070788468154621979332447124214190930032532875474111385540031983853) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (128846780520526047353980903520748237164558192146984716685805148281890305830440516985989160386503345040398674647939693174237471377327551725987847894978674585829747258863853 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (185299445858332689218918043525580692308597255971487589083964568069490744529067934110562368491662502862013370662556499192158742555004738138194130018964056098693480164839187 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G002082E0AtanShifted.lo) = N3.frac (185299445858332689218918043525580692308597255971487589083964568069490744529067934110562368491662502862013370662556499192158742555004738138194130018964056098693480164839187) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G002082E0AtanPositive.lo = N3.frac (185299445858150797826963117706456061667805037558265513281911073289555474868022500785860363674054834152987070788468154621979332447124214190930032532875474111385540031983853) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a4b95c52199e1b6b
  have hBridge46 : q11EdgeS005G002082E0AtanPositive.hi = N3.frac (185299445858332689218918043525580692308597255971487589083964568069490744529067934110562368491662502862013370662556499192158742555004738138194130018964056098693480164839187) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_da01d03e1315ca0b
  have hInt47 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (185299445858150797826963117706456061667805037558265513281911073289555474868022500785860363674054834152987070788468154621979332447124214190930032532875474111385540031983853 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (185299445858150797826963117706456061667805037558265513281911073289555474868022500785860363674054834152987070788468154621979332447124214190930032532875474111385540031983853 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G002082E0AtanShifted.hi) = q11EdgeS005G002082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (185299445858332689218918043525580692308597255971487589083964568069490744529067934110562368491662502862013370662556499192158742555004738138194130018964056098693480164839187 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (185299445858332689218918043525580692308597255971487589083964568069490744529067934110562368491662502862013370662556499192158742555004738138194130018964056098693480164839187 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G002082E0AtanShifted.lo) = q11EdgeS005G002082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G002082E0AtanValue_exact : atanI q11EdgeS005G002082E0AtanArgument = q11EdgeS005G002082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G002082E0AtanArgument q11EdgeS005G002082E0AtanMagnitude q11EdgeS005G002082E0AtanPositive q11EdgeS005G002082E0AtanValue
    q11EdgeS005G002082E0AtanMagnitude_exact q11EdgeS005G002082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G002082E0AtanArgument = N3.frac (724828354544816321729) (544481961637500000000) := by simp only [q11EdgeS005G002082E0AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (544481961637500000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 544481961637500000000 ≤ (724828354544816321729 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G002082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G002082E0AtanPositive.lo = N3.frac (185299445858150797826963117706456061667805037558265513281911073289555474868022500785860363674054834152987070788468154621979332447124214190930032532875474111385540031983853) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a4b95c52199e1b6b
  have hBridge10 : q11EdgeS005G002082E0AtanPositive.hi = N3.frac (185299445858332689218918043525580692308597255971487589083964568069490744529067934110562368491662502862013370662556499192158742555004738138194130018964056098693480164839187) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_da01d03e1315ca0b
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1018736758727 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) ≤ (185299445858150797826963117706456061667805037558265513281911073289555474868022500785860363674054834152987070788468154621979332447124214190930032532875474111385540031983853 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 88749080603305898179911700799940796509484222369217906993146056736798973321295345006046181747041155432989475562018828065456082302946061707474961768334255275377314578300928 rfl
  have hInt13 : (185299445858150797826963117706456061667805037558265513281911073289555474868022500785860363674054834152987070788468154621979332447124214190930032532875474111385540031983853 : Int) * 1099511627776 < ((1018736758727 : Int)+1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 111242618524137828131318944129528609701993969042470804815494974724640841754454119681341108439618394207393676953342965823717896810971863002387212066929744724622685421699071 rfl
  have hBridge14 : (rdn q11EdgeS005G002082E0AtanPositive.lo) = N3.frac (1018736758727) 1099511627776 := root129_rdn_cert (1018736758727 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1018736758729 : Int)-1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) < (185299445858332689218918043525580692308597255971487589083964568069490744529067934110562368491662502862013370662556499192158742555004738138194130018964056098693480164839187 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 88749081922665090075733843142689404013930397051028004100652274204931330979922747457060699962429084345785905433791310251464753773124745690419084125656482920703299642458111 rfl
  have hInt17 : (185299445858332689218918043525580692308597255971487589083964568069490744529067934110562368491662502862013370662556499192158742555004738138194130018964056098693480164839187 : Int) * 1099511627776 ≤ (1018736758729 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 111242617204778636235496801786780002197547794360660707707988757256508484095826717230326590224230465294597247081570483637709225340793179019443089709607517079296700357541888 rfl
  have hBridge18 : (rup q11EdgeS005G002082E0AtanPositive.hi) = N3.frac (1018736758729) 1099511627776 := root129_rup_cert (1018736758729 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G002082E0AtanValue.lo = N3.frac (1018736758727) (1099511627776) := by simp only [q11EdgeS005G002082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G002082E0AtanValue.hi = N3.frac (1018736758729) (1099511627776) := by simp only [q11EdgeS005G002082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1018736758727 : Int) * 1099511627776 = (1018736758727 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G002082E0AtanPositive.lo) = q11EdgeS005G002082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1018736758729 : Int) * 1099511627776 = (1018736758729 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G002082E0AtanPositive.hi) = q11EdgeS005G002082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G002082E0 : EV := ⟨⟨((491551875165 : Rat) / 1099511627776), ((245775937585 : Rat) / 549755813888)⟩, ⟨((668857158551 : Rat) / 1099511627776), ((83607144819 : Rat) / 137438953472)⟩, ⟨((1018736758727 : Rat) / 1099511627776), ((1018736758729 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G002082E0AtU_exact : edge q11EdgeS005G002082E0U q11EdgeS005G002082Y = q11EdgeS005G002082E0 := by
  refine q11Edge082_exact q11EdgeS005G002082E0U q11EdgeS005G002082Y q11EdgeS005G002082E0LogArgument q11EdgeS005G002082E0AtanArgument q11EdgeS005G002082E0LogValue q11EdgeS005G002082E0AtanValue q11EdgeS005G002082E0
    q11EdgeS005G002082E0LogArgument_exact q11EdgeS005G002082E0AtanArgument_exact q11EdgeS005G002082E0LogValue_exact q11EdgeS005G002082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G002082E0U = N3.frac (724828354544816321729) (493403098902687605000) := by simp only [q11EdgeS005G002082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 493403098902687605000 ≤ (724828354544816321729 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G002082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (98680619780537521 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 98680619780537521 ≤ (108896392327500000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G002082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G002082E0LogValue.lo = N3.frac (668857158551) (549755813888) := by simp only [q11EdgeS005G002082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G002082E0LogValue.hi = N3.frac (83607144819) (68719476736) := by simp only [q11EdgeS005G002082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (668857158551 : Int) * (1099511627776 : Int) = (668857158551 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082E0LogValue.lo) = N3.frac (668857158551) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (83607144819 : Int) * (137438953472 : Int) = (83607144819 : Int) * 2 * 68719476736 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082E0LogValue.hi) = N3.frac (83607144819) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G002082E0AtanValue.lo = N3.frac (1018736758727) (1099511627776) := by simp only [q11EdgeS005G002082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G002082E0AtanValue.hi = N3.frac (1018736758729) (1099511627776) := by simp only [q11EdgeS005G002082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((668857158551 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-430654469225 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082E0LogValue.lo) - (1 : Rat)) = N3.frac (-430654469225) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (493403098902687605000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (21700097776968670719790756659200 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (724828354544816321729 : Int) * (-430654469225 : Int) * (21700097776968670719790756659200 : Int) = (-12486022812229119580372773171601 : Int) * 493403098902687605000 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G002082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082E0LogValue.lo) - (1 : Rat))) = N3.frac (-12486022812229119580372773171601) (21700097776968670719790756659200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (98680619780537521 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (3390640277651354799967305728 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (108896392327500000 : Int) * (1018736758727 : Int) * (3390640277651354799967305728 : Int) = (3466773679899409420846640625 : Int) * 98680619780537521 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G002082Y * q11EdgeS005G002082E0AtanValue.lo) = N3.frac (3466773679899409420846640625) (3390640277651354799967305728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (21700097776968670719790756659200 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (3390640277651354799967305728 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (21700097776968670719790756659200 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-12486022812229119580372773171601 : Int) * 3390640277651354799967305728 + (3466773679899409420846640625 : Int) * 21700097776968670719790756659200) * (21700097776968670719790756659200 : Int) = (9701328739127100713045726828399 : Int) * 21700097776968670719790756659200 * 3390640277651354799967305728 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G002082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS005G002082Y * q11EdgeS005G002082E0AtanValue.lo)) = N3.frac (9701328739127100713045726828399) (21700097776968670719790756659200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((83607144819 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-53831808653 : Int) * 137438953472 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082E0LogValue.hi) - (1 : Rat)) = N3.frac (-53831808653) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (493403098902687605000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (67812805553027095999346114560000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (724828354544816321729 : Int) * (-53831808653 : Int) * (67812805553027095999346114560000 : Int) = (-39018821288125395144346814121037 : Int) * 493403098902687605000 * 137438953472 := by decide +kernel
  have hBridge67 : (q11EdgeS005G002082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082E0LogValue.hi) - (1 : Rat))) = N3.frac (-39018821288125395144346814121037) (67812805553027095999346114560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (98680619780537521 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (3390640277651354799967305728 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (108896392327500000 : Int) * (1018736758729 : Int) * (3390640277651354799967305728 : Int) = (3466773679906215445367109375 : Int) * 98680619780537521 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G002082Y * q11EdgeS005G002082E0AtanValue.hi) = N3.frac (3466773679906215445367109375) (3390640277651354799967305728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (67812805553027095999346114560000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (3390640277651354799967305728 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (67812805553027095999346114560000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-39018821288125395144346814121037 : Int) * 3390640277651354799967305728 + (3466773679906215445367109375 : Int) * 67812805553027095999346114560000) * (67812805553027095999346114560000 : Int) = (30316652309998913762995373378963 : Int) * 67812805553027095999346114560000 * 3390640277651354799967305728 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G002082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS005G002082Y * q11EdgeS005G002082E0AtanValue.hi)) = N3.frac (30316652309998913762995373378963) (67812805553027095999346114560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (21700097776968670719790756659200 : Nat) := by decide +kernel
  have hInt79 : (491551875165 : Int) * 21700097776968670719790756659200 ≤ (9701328739127100713045726828399 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (9701328739127100713045726828399 : Int) * 1099511627776 < ((491551875165 : Int)+1) * 21700097776968670719790756659200 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G002082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS005G002082Y * q11EdgeS005G002082E0AtanValue.lo))) = N3.frac (491551875165) 1099511627776 := root129_rdn_cert (491551875165 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (67812805553027095999346114560000 : Nat) := by decide +kernel
  have hInt83 : ((491551875170 : Int)-1) * 67812805553027095999346114560000 < (30316652309998913762995373378963 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (30316652309998913762995373378963 : Int) * 1099511627776 ≤ (491551875170 : Int) * 67812805553027095999346114560000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G002082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS005G002082Y * q11EdgeS005G002082E0AtanValue.hi))) = N3.frac (491551875170) 1099511627776 := root129_rup_cert (491551875170 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G002082E0.g.lo = N3.frac (491551875165) (1099511627776) := by simp only [q11EdgeS005G002082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (491551875165 : Int) * 1099511627776 = (491551875165 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G002082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS005G002082Y * q11EdgeS005G002082E0AtanValue.lo))) = q11EdgeS005G002082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G002082E0.g.hi = N3.frac (245775937585) (549755813888) := by simp only [q11EdgeS005G002082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (491551875170 : Int) * 549755813888 = (245775937585 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G002082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS005G002082Y * q11EdgeS005G002082E0AtanValue.hi))) = q11EdgeS005G002082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G002082E0.l.lo = N3.frac (668857158551) (1099511627776) := by simp only [q11EdgeS005G002082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (668857158551 : Int) * 1099511627776 = (668857158551 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082E0LogValue.lo) = q11EdgeS005G002082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G002082E0.l.hi = N3.frac (83607144819) (137438953472) := by simp only [q11EdgeS005G002082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (83607144819 : Int) * 137438953472 = (83607144819 : Int) * 137438953472 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082E0LogValue.hi) = q11EdgeS005G002082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G002082E0.a.lo = N3.frac (1018736758727) (1099511627776) := by simp only [q11EdgeS005G002082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1018736758727 : Int) * 1099511627776 = (1018736758727 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G002082E0AtanValue.lo = q11EdgeS005G002082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G002082E0.a.hi = N3.frac (1018736758729) (1099511627776) := by simp only [q11EdgeS005G002082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (1018736758729 : Int) * 1099511627776 = (1018736758729 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G002082E0AtanValue.hi = q11EdgeS005G002082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G002082E0_exact : edge (q11EdgeS005G002082X) q11EdgeS005G002082Y = q11EdgeS005G002082E0 := by
  rw [q11EdgeS005G002082E0U_exact]
  exact q11EdgeS005G002082E0AtU_exact

end Li2Lean.P0.Q11Data
end
