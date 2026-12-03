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

def q11EdgeS005G002082P08U : Rat := ((108074480916456815479 : Rat) / 493403098902687605000)
def q11EdgeS005G002082P08LogArgument : Rat := ((308140699973981610071997096477909853999441 : Rat) / 243446618006775326481245492220636025000000)
def q11EdgeS005G002082P08AtanArgument : Rat := ((108074480916456815479 : Rat) / 544481961637500000000)
theorem q11EdgeS005G002082P08U_exact : q11EdgeS005G002082X - pinnedEdge 8 = q11EdgeS005G002082P08U := by
  have hBridge1 : q11EdgeS005G002082X = N3.frac (724828354544816321729) (493403098902687605000) := by simp only [q11EdgeS005G002082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (493403098902687605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (493403098902687605000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((724828354544816321729 : Int) * 32 - (40 : Int) * 493403098902687605000) * (493403098902687605000 : Int) = (108074480916456815479 : Int) * 493403098902687605000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G002082X - pinnedEdge 8) = N3.frac (108074480916456815479) (493403098902687605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G002082P08U = N3.frac (108074480916456815479) (493403098902687605000) := by simp only [q11EdgeS005G002082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (493403098902687605000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (493403098902687605000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (108074480916456815479 : Int) * 493403098902687605000 = (108074480916456815479 : Int) * 493403098902687605000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G002082X - pinnedEdge 8) = q11EdgeS005G002082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G002082P08LogArgument_exact : q11EdgeS005G002082P08U ^ 2 + q11EdgeS005G002082Y ^ 2 = q11EdgeS005G002082P08LogArgument := by
  have hBridge1 : q11EdgeS005G002082P08U = N3.frac (108074480916456815479) (493403098902687605000) := by simp only [q11EdgeS005G002082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (493403098902687605000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (493403098902687605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (243446618006775326481245492220636025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (108074480916456815479 : Int) * (108074480916456815479 : Int) * (243446618006775326481245492220636025000000 : Int) = (11680093425361588390590846477909853999441 : Int) * 493403098902687605000 * 493403098902687605000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G002082P08U * q11EdgeS005G002082P08U) = N3.frac (11680093425361588390590846477909853999441) (243446618006775326481245492220636025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P08U ^ 2) = (q11EdgeS005G002082P08U * q11EdgeS005G002082P08U) := pow_two q11EdgeS005G002082P08U
  have hBridge8 : (q11EdgeS005G002082P08U ^ 2) = N3.frac (11680093425361588390590846477909853999441) (243446618006775326481245492220636025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((11680093425361588390590846477909853999441 : Int) * 9737864720271013059249819688825441 + (11858424261944800867256250000000000 : Int) * 243446618006775326481245492220636025000000) * (243446618006775326481245492220636025000000 : Int) = (308140699973981610071997096477909853999441 : Int) * 243446618006775326481245492220636025000000 * 9737864720271013059249819688825441 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G002082P08U ^ 2) + (q11EdgeS005G002082Y ^ 2)) = N3.frac (308140699973981610071997096477909853999441) (243446618006775326481245492220636025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G002082P08LogArgument = N3.frac (308140699973981610071997096477909853999441) (243446618006775326481245492220636025000000) := by simp only [q11EdgeS005G002082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (243446618006775326481245492220636025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (243446618006775326481245492220636025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (308140699973981610071997096477909853999441 : Int) * 243446618006775326481245492220636025000000 = (308140699973981610071997096477909853999441 : Int) * 243446618006775326481245492220636025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G002082P08U ^ 2) + (q11EdgeS005G002082Y ^ 2)) = q11EdgeS005G002082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G002082P08AtanArgument_exact : q11EdgeS005G002082P08U / q11EdgeS005G002082Y = q11EdgeS005G002082P08AtanArgument := by
  have hBridge1 : q11EdgeS005G002082P08U = N3.frac (108074480916456815479) (493403098902687605000) := by simp only [q11EdgeS005G002082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G002082Y = N3.frac (108896392327500000) (98680619780537521) := by simp only [q11EdgeS005G002082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (493403098902687605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (98680619780537521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (544481961637500000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (108896392327500000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (108074480916456815479 : Int) * 98680619780537521 * (544481961637500000000 : Int) = (108074480916456815479 : Int) * 493403098902687605000 * (108896392327500000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G002082P08U / q11EdgeS005G002082Y) = N3.frac (108074480916456815479) (544481961637500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G002082P08AtanArgument = N3.frac (108074480916456815479) (544481961637500000000) := by simp only [q11EdgeS005G002082P08AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (544481961637500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (544481961637500000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (108074480916456815479 : Int) * 544481961637500000000 = (108074480916456815479 : Int) * 544481961637500000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G002082P08U / q11EdgeS005G002082Y) = q11EdgeS005G002082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G002082P08LogK : Int := 0
def q11EdgeS005G002082P08LogDown : Rat := ((695849228439 : Rat) / 549755813888)
def q11EdgeS005G002082P08LogUp : Rat := ((1391698456879 : Rat) / 1099511627776)
def q11EdgeS005G002082P08LogY : Rat := ((146093414551 : Rat) / 1245605042327)
theorem q11EdgeS005G002082P08LogK_exact : logRed q11EdgeS005G002082P08LogArgument = q11EdgeS005G002082P08LogK := by
  have hBridge1 : q11EdgeS005G002082P08LogArgument = N3.frac (308140699973981610071997096477909853999441) (243446618006775326481245492220636025000000) := by simp only [q11EdgeS005G002082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (243446618006775326481245492220636025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (78070544107330723139123215765890980490161 : Int) * 308140699973981610071997096477909853999441 + (-98817195759577056592700181939675814025296 : Int) * 243446618006775326481245492220636025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G002082P08LogArgument.num = (308140699973981610071997096477909853999441 : Int) ∧ q11EdgeS005G002082P08LogArgument.den = (243446618006775326481245492220636025000000 : Nat) := N3.canonical hInt2 (78070544107330723139123215765890980490161) (-98817195759577056592700181939675814025296) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 308140699973981610071997096477909853999441 := by decide +kernel
  have hInt6 : (308140699973981610071997096477909853999441 : Nat) < 2 ^ (137 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 308140699973981610071997096477909853999441 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 137 ≤ 243446618006775326481245492220636025000000 := by decide +kernel
  have hInt9 : (243446618006775326481245492220636025000000 : Nat) < 2 ^ (137 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 243446618006775326481245492220636025000000 = 137 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (243446618006775326481245492220636025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (243446618006775326481245492220636025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (308140699973981610071997096477909853999441 : Int) * 1 * (243446618006775326481245492220636025000000 : Int) = (308140699973981610071997096477909853999441 : Int) * 243446618006775326481245492220636025000000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G002082P08LogArgument / pow2z (0 : Int)) = N3.frac (308140699973981610071997096477909853999441) (243446618006775326481245492220636025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (243446618006775326481245492220636025000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (308140699973981610071997096477909853999441 : Int) * 3 ≤ (4 : Int) * 243446618006775326481245492220636025000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G002082P08LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (243446618006775326481245492220636025000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 243446618006775326481245492220636025000000 ≤ (308140699973981610071997096477909853999441 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G002082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (137 : Int) - 137 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G002082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G002082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 308140699973981610071997096477909853999441 : Int) - (Nat.log2 243446618006775326481245492220636025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G002082P08LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS005G002082P08LogDown_exact : rdn (q11EdgeS005G002082P08LogArgument / pow2z q11EdgeS005G002082P08LogK) = q11EdgeS005G002082P08LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G002082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G002082P08LogK]
  have hBridge8 : pow2z q11EdgeS005G002082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082P08LogArgument = N3.frac (308140699973981610071997096477909853999441) (243446618006775326481245492220636025000000) := by simp only [q11EdgeS005G002082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (243446618006775326481245492220636025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (243446618006775326481245492220636025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (308140699973981610071997096477909853999441 : Int) * 1 * (243446618006775326481245492220636025000000 : Int) = (308140699973981610071997096477909853999441 : Int) * 243446618006775326481245492220636025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G002082P08LogArgument / pow2z q11EdgeS005G002082P08LogK) = N3.frac (308140699973981610071997096477909853999441) (243446618006775326481245492220636025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (243446618006775326481245492220636025000000 : Nat) := by decide +kernel
  have hInt17 : (1391698456878 : Int) * 243446618006775326481245492220636025000000 ≤ (308140699973981610071997096477909853999441 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (308140699973981610071997096477909853999441 : Int) * 1099511627776 < ((1391698456878 : Int)+1) * 243446618006775326481245492220636025000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G002082P08LogArgument / pow2z q11EdgeS005G002082P08LogK)) = N3.frac (1391698456878) 1099511627776 := root129_rdn_cert (1391698456878 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G002082P08LogDown = N3.frac (695849228439) (549755813888) := by simp only [q11EdgeS005G002082P08LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1391698456878 : Int) * 549755813888 = (695849228439 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G002082P08LogArgument / pow2z q11EdgeS005G002082P08LogK)) = q11EdgeS005G002082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G002082P08LogUp_exact : rup (q11EdgeS005G002082P08LogArgument / pow2z q11EdgeS005G002082P08LogK) = q11EdgeS005G002082P08LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G002082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G002082P08LogK]
  have hBridge8 : pow2z q11EdgeS005G002082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082P08LogArgument = N3.frac (308140699973981610071997096477909853999441) (243446618006775326481245492220636025000000) := by simp only [q11EdgeS005G002082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (243446618006775326481245492220636025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (243446618006775326481245492220636025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (308140699973981610071997096477909853999441 : Int) * 1 * (243446618006775326481245492220636025000000 : Int) = (308140699973981610071997096477909853999441 : Int) * 243446618006775326481245492220636025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G002082P08LogArgument / pow2z q11EdgeS005G002082P08LogK) = N3.frac (308140699973981610071997096477909853999441) (243446618006775326481245492220636025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (243446618006775326481245492220636025000000 : Nat) := by decide +kernel
  have hInt17 : ((1391698456879 : Int)-1) * 243446618006775326481245492220636025000000 < (308140699973981610071997096477909853999441 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (308140699973981610071997096477909853999441 : Int) * 1099511627776 ≤ (1391698456879 : Int) * 243446618006775326481245492220636025000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G002082P08LogArgument / pow2z q11EdgeS005G002082P08LogK)) = N3.frac (1391698456879) 1099511627776 := root129_rup_cert (1391698456879 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G002082P08LogUp = N3.frac (1391698456879) (1099511627776) := by simp only [q11EdgeS005G002082P08LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1391698456879 : Int) * 1099511627776 = (1391698456879 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G002082P08LogArgument / pow2z q11EdgeS005G002082P08LogK)) = q11EdgeS005G002082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G002082P08LogY_exact : logCoordinate q11EdgeS005G002082P08LogDown = q11EdgeS005G002082P08LogY := by
  have hBridge1 : q11EdgeS005G002082P08LogDown = N3.frac (695849228439) (549755813888) := by simp only [q11EdgeS005G002082P08LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((695849228439 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (146093414551 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G002082P08LogDown - (1 : Rat)) = N3.frac (146093414551) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((695849228439 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1245605042327 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G002082P08LogDown + (1 : Rat)) = N3.frac (1245605042327) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1245605042327 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1245605042327 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (146093414551 : Int) * 549755813888 * (1245605042327 : Int) = (146093414551 : Int) * 549755813888 * (1245605042327 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G002082P08LogDown - (1 : Rat)) / (q11EdgeS005G002082P08LogDown + (1 : Rat))) = N3.frac (146093414551) (1245605042327) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G002082P08LogDown = ((q11EdgeS005G002082P08LogDown - (1 : Rat)) / (q11EdgeS005G002082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G002082P08LogDown = N3.frac (146093414551) (1245605042327) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G002082P08LogY = N3.frac (146093414551) (1245605042327) := by simp only [q11EdgeS005G002082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1245605042327 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1245605042327 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (146093414551 : Int) * 1245605042327 = (146093414551 : Int) * 1245605042327 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G002082P08LogDown = q11EdgeS005G002082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G002082P08LogH0 : Rat := ((4471077221064356042972760531819295796342809441251083211096017221050701596166840760375582831372672341259160670460163630883956 : Rat) / 4450499691018658678380788535563148210071977844625231169367329650254994346840519137014376254668684340853429380246253154596255)
def q11EdgeS005G002082P08LogH1 : Rat := ((964121938039933191906200943520756614335583959967926264188522559798238694653280472562722732810996101 : Rat) / 2868455124533142780503949855783772465674478724766794199192316278089642140825047102604103324575282095)
def q11EdgeS005G002082P08LogH2 : Rat := ((373430311816893721334594510184874028027052351300217780445864843344408671136 : Rat) / 1848788983867373938519084728495259572562265474942735677884835751820316709055)
def q11EdgeS005G002082P08LogH3 : Rat := ((240896416556811676819913645874760549172519797423055 : Rat) / 1668225153215852672915050985829622022473169379043413)
def q11EdgeS005G002082P08LogH4 : Rat := ((17258940708151455124108628 : Rat) / 153601660225574298695917971)
def q11EdgeS005G002082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G002082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G002082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G002082P08LogP1 : Rat := ((21343285775170338531601 : Rat) / 1551531921470447461574929)
def q11EdgeS005G002082P08LogP2 : Rat := ((455535847680588518541937037766897984875623201 : Rat) / 2407251303341778748795167367719512297941081355041)
def q11EdgeS005G002082P08LogP3 : Rat := ((9722631777881266978809976769035805043023462893031745337678107274801 : Rat) / 3734927240136108966705221673727797116287404999884314500777445963273367089)
def q11EdgeS005G002082P08LogP4 : Rat := ((207512908522072343968153718610738299265682419911706324187676857363082465947769558129486401 : Rat) / 5794858837440692485866565365219742354897936817710695351903669248665943718838478995159804696111681)
def q11EdgeS005G002082P08LogP5 : Rat := ((4429007308623370376662304757606950998900133446176506784991342239386656150637669695159715861812151100766638258001 : Rat) / 8990908466704360966425835425380097394084803726515618523974403333848473427960644721241164150845826951219049253022733645649)
def q11EdgeS005G002082P08LogP6 : Rat := ((94529568688266646394173963046459479567806383095244174300561352249676901607276402819424065622127113608212651975967248182012038929589601 : Rat) / 13949681489110731774729696609706246731751650476967002591511583792524950020370263633982033615733103616846566335063990009061034648594952979348333921)
theorem q11EdgeS005G002082P08LogH6_exact : hsum (q11EdgeS005G002082P08LogY ^ 2) 6 0 = q11EdgeS005G002082P08LogH6 := by
  have hBridge1 : q11EdgeS005G002082P08LogY = N3.frac (146093414551) (1245605042327) := by simp only [q11EdgeS005G002082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1245605042327 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1245605042327 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1551531921470447461574929 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (146093414551 : Int) * (146093414551 : Int) * (1551531921470447461574929 : Int) = (21343285775170338531601 : Int) * 1245605042327 * 1245605042327 := by decide +kernel
  have hBridge6 : (q11EdgeS005G002082P08LogY * q11EdgeS005G002082P08LogY) = N3.frac (21343285775170338531601) (1551531921470447461574929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P08LogY ^ 2) = (q11EdgeS005G002082P08LogY * q11EdgeS005G002082P08LogY) := pow_two q11EdgeS005G002082P08LogY
  have hBridge8 : (q11EdgeS005G002082P08LogY ^ 2) = N3.frac (21343285775170338531601) (1551531921470447461574929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082P08LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G002082P08LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G002082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G002082P08LogH5_exact : hsum (q11EdgeS005G002082P08LogY ^ 2) 5 1 = q11EdgeS005G002082P08LogH5 := by
  have hBridge1 : q11EdgeS005G002082P08LogY = N3.frac (146093414551) (1245605042327) := by simp only [q11EdgeS005G002082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1245605042327 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1245605042327 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1551531921470447461574929 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (146093414551 : Int) * (146093414551 : Int) * (1551531921470447461574929 : Int) = (21343285775170338531601 : Int) * 1245605042327 * 1245605042327 := by decide +kernel
  have hBridge6 : (q11EdgeS005G002082P08LogY * q11EdgeS005G002082P08LogY) = N3.frac (21343285775170338531601) (1551531921470447461574929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P08LogY ^ 2) = (q11EdgeS005G002082P08LogY * q11EdgeS005G002082P08LogY) := pow_two q11EdgeS005G002082P08LogY
  have hBridge8 : (q11EdgeS005G002082P08LogY ^ 2) = N3.frac (21343285775170338531601) (1551531921470447461574929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082P08LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G002082P08LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G002082P08LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G002082P08LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1551531921470447461574929 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (21343285775170338531601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1551531921470447461574929 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G002082P08LogY ^ 2) * q11EdgeS005G002082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G002082P08LogY ^ 2) * q11EdgeS005G002082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G002082P08LogY ^ 2) * q11EdgeS005G002082P08LogH6)) = q11EdgeS005G002082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G002082P08LogY ^ 2) 5 0 q11EdgeS005G002082P08LogH6 q11EdgeS005G002082P08LogH5 q11EdgeS005G002082P08LogH6_exact hBridge32
theorem q11EdgeS005G002082P08LogH4_exact : hsum (q11EdgeS005G002082P08LogY ^ 2) 4 2 = q11EdgeS005G002082P08LogH4 := by
  have hBridge1 : q11EdgeS005G002082P08LogY = N3.frac (146093414551) (1245605042327) := by simp only [q11EdgeS005G002082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1245605042327 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1245605042327 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1551531921470447461574929 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (146093414551 : Int) * (146093414551 : Int) * (1551531921470447461574929 : Int) = (21343285775170338531601 : Int) * 1245605042327 * 1245605042327 := by decide +kernel
  have hBridge6 : (q11EdgeS005G002082P08LogY * q11EdgeS005G002082P08LogY) = N3.frac (21343285775170338531601) (1551531921470447461574929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P08LogY ^ 2) = (q11EdgeS005G002082P08LogY * q11EdgeS005G002082P08LogY) := pow_two q11EdgeS005G002082P08LogY
  have hBridge8 : (q11EdgeS005G002082P08LogY ^ 2) = N3.frac (21343285775170338531601) (1551531921470447461574929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082P08LogH4 = N3.frac (17258940708151455124108628) (153601660225574298695917971) := by simp only [q11EdgeS005G002082P08LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G002082P08LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G002082P08LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1551531921470447461574929 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (17066851136174922077324219 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (21343285775170338531601 : Int) * (1 : Int) * (17066851136174922077324219 : Int) = (21343285775170338531601 : Int) * 1551531921470447461574929 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G002082P08LogY ^ 2) * q11EdgeS005G002082P08LogH5) = N3.frac (21343285775170338531601) (17066851136174922077324219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (17066851136174922077324219 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (153601660225574298695917971 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 17066851136174922077324219 + (21343285775170338531601 : Int) * 9) * (153601660225574298695917971 : Int) = (17258940708151455124108628 : Int) * 9 * 17066851136174922077324219 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G002082P08LogY ^ 2) * q11EdgeS005G002082P08LogH5)) = N3.frac (17258940708151455124108628) (153601660225574298695917971) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (153601660225574298695917971 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (153601660225574298695917971 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (17258940708151455124108628 : Int) * 153601660225574298695917971 = (17258940708151455124108628 : Int) * 153601660225574298695917971 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G002082P08LogY ^ 2) * q11EdgeS005G002082P08LogH5)) = q11EdgeS005G002082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G002082P08LogY ^ 2) 4 1 q11EdgeS005G002082P08LogH5 q11EdgeS005G002082P08LogH4 q11EdgeS005G002082P08LogH5_exact hBridge32
theorem q11EdgeS005G002082P08LogH3_exact : hsum (q11EdgeS005G002082P08LogY ^ 2) 3 3 = q11EdgeS005G002082P08LogH3 := by
  have hBridge1 : q11EdgeS005G002082P08LogY = N3.frac (146093414551) (1245605042327) := by simp only [q11EdgeS005G002082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1245605042327 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1245605042327 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1551531921470447461574929 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (146093414551 : Int) * (146093414551 : Int) * (1551531921470447461574929 : Int) = (21343285775170338531601 : Int) * 1245605042327 * 1245605042327 := by decide +kernel
  have hBridge6 : (q11EdgeS005G002082P08LogY * q11EdgeS005G002082P08LogY) = N3.frac (21343285775170338531601) (1551531921470447461574929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P08LogY ^ 2) = (q11EdgeS005G002082P08LogY * q11EdgeS005G002082P08LogY) := pow_two q11EdgeS005G002082P08LogY
  have hBridge8 : (q11EdgeS005G002082P08LogY ^ 2) = N3.frac (21343285775170338531601) (1551531921470447461574929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082P08LogH3 = N3.frac (240896416556811676819913645874760549172519797423055) (1668225153215852672915050985829622022473169379043413) := by simp only [q11EdgeS005G002082P08LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G002082P08LogH4 = N3.frac (17258940708151455124108628) (153601660225574298695917971) := by simp only [q11EdgeS005G002082P08LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1551531921470447461574929 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (153601660225574298695917971 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (238317879030836096130721569404231717496167054149059 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (21343285775170338531601 : Int) * (17258940708151455124108628 : Int) * (238317879030836096130721569404231717496167054149059 : Int) = (368362503710797241313153781504118810907534753428 : Int) * 1551531921470447461574929 * 153601660225574298695917971 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G002082P08LogY ^ 2) * q11EdgeS005G002082P08LogH4) = N3.frac (368362503710797241313153781504118810907534753428) (238317879030836096130721569404231717496167054149059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (238317879030836096130721569404231717496167054149059 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1668225153215852672915050985829622022473169379043413 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 238317879030836096130721569404231717496167054149059 + (368362503710797241313153781504118810907534753428 : Int) * 7) * (1668225153215852672915050985829622022473169379043413 : Int) = (240896416556811676819913645874760549172519797423055 : Int) * 7 * 238317879030836096130721569404231717496167054149059 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G002082P08LogY ^ 2) * q11EdgeS005G002082P08LogH4)) = N3.frac (240896416556811676819913645874760549172519797423055) (1668225153215852672915050985829622022473169379043413) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1668225153215852672915050985829622022473169379043413 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1668225153215852672915050985829622022473169379043413 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (240896416556811676819913645874760549172519797423055 : Int) * 1668225153215852672915050985829622022473169379043413 = (240896416556811676819913645874760549172519797423055 : Int) * 1668225153215852672915050985829622022473169379043413 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G002082P08LogY ^ 2) * q11EdgeS005G002082P08LogH4)) = q11EdgeS005G002082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G002082P08LogY ^ 2) 3 2 q11EdgeS005G002082P08LogH4 q11EdgeS005G002082P08LogH3 q11EdgeS005G002082P08LogH4_exact hBridge32
theorem q11EdgeS005G002082P08LogH2_exact : hsum (q11EdgeS005G002082P08LogY ^ 2) 2 4 = q11EdgeS005G002082P08LogH2 := by
  have hBridge1 : q11EdgeS005G002082P08LogY = N3.frac (146093414551) (1245605042327) := by simp only [q11EdgeS005G002082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1245605042327 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1245605042327 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1551531921470447461574929 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (146093414551 : Int) * (146093414551 : Int) * (1551531921470447461574929 : Int) = (21343285775170338531601 : Int) * 1245605042327 * 1245605042327 := by decide +kernel
  have hBridge6 : (q11EdgeS005G002082P08LogY * q11EdgeS005G002082P08LogY) = N3.frac (21343285775170338531601) (1551531921470447461574929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P08LogY ^ 2) = (q11EdgeS005G002082P08LogY * q11EdgeS005G002082P08LogY) := pow_two q11EdgeS005G002082P08LogY
  have hBridge8 : (q11EdgeS005G002082P08LogY ^ 2) = N3.frac (21343285775170338531601) (1551531921470447461574929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082P08LogH2 = N3.frac (373430311816893721334594510184874028027052351300217780445864843344408671136) (1848788983867373938519084728495259572562265474942735677884835751820316709055) := by simp only [q11EdgeS005G002082P08LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G002082P08LogH3 = N3.frac (240896416556811676819913645874760549172519797423055) (1668225153215852672915050985829622022473169379043413) := by simp only [q11EdgeS005G002082P08LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1551531921470447461574929 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1668225153215852672915050985829622022473169379043413 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (369757796773474787703816945699051914512453094988547135576967150364063341811 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (21343285775170338531601 : Int) * (240896416556811676819913645874760549172519797423055 : Int) * (369757796773474787703816945699051914512453094988547135576967150364063341811 : Int) = (734503008683786726155512897164422702919851262334128973779538596069065865 : Int) * 1551531921470447461574929 * 1668225153215852672915050985829622022473169379043413 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G002082P08LogY ^ 2) * q11EdgeS005G002082P08LogH3) = N3.frac (734503008683786726155512897164422702919851262334128973779538596069065865) (369757796773474787703816945699051914512453094988547135576967150364063341811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (369757796773474787703816945699051914512453094988547135576967150364063341811 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1848788983867373938519084728495259572562265474942735677884835751820316709055 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 369757796773474787703816945699051914512453094988547135576967150364063341811 + (734503008683786726155512897164422702919851262334128973779538596069065865 : Int) * 5) * (1848788983867373938519084728495259572562265474942735677884835751820316709055 : Int) = (373430311816893721334594510184874028027052351300217780445864843344408671136 : Int) * 5 * 369757796773474787703816945699051914512453094988547135576967150364063341811 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G002082P08LogY ^ 2) * q11EdgeS005G002082P08LogH3)) = N3.frac (373430311816893721334594510184874028027052351300217780445864843344408671136) (1848788983867373938519084728495259572562265474942735677884835751820316709055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1848788983867373938519084728495259572562265474942735677884835751820316709055 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1848788983867373938519084728495259572562265474942735677884835751820316709055 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (373430311816893721334594510184874028027052351300217780445864843344408671136 : Int) * 1848788983867373938519084728495259572562265474942735677884835751820316709055 = (373430311816893721334594510184874028027052351300217780445864843344408671136 : Int) * 1848788983867373938519084728495259572562265474942735677884835751820316709055 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G002082P08LogY ^ 2) * q11EdgeS005G002082P08LogH3)) = q11EdgeS005G002082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G002082P08LogY ^ 2) 2 3 q11EdgeS005G002082P08LogH3 q11EdgeS005G002082P08LogH2 q11EdgeS005G002082P08LogH3_exact hBridge32
theorem q11EdgeS005G002082P08LogH1_exact : hsum (q11EdgeS005G002082P08LogY ^ 2) 1 5 = q11EdgeS005G002082P08LogH1 := by
  have hBridge1 : q11EdgeS005G002082P08LogY = N3.frac (146093414551) (1245605042327) := by simp only [q11EdgeS005G002082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1245605042327 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1245605042327 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1551531921470447461574929 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (146093414551 : Int) * (146093414551 : Int) * (1551531921470447461574929 : Int) = (21343285775170338531601 : Int) * 1245605042327 * 1245605042327 := by decide +kernel
  have hBridge6 : (q11EdgeS005G002082P08LogY * q11EdgeS005G002082P08LogY) = N3.frac (21343285775170338531601) (1551531921470447461574929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P08LogY ^ 2) = (q11EdgeS005G002082P08LogY * q11EdgeS005G002082P08LogY) := pow_two q11EdgeS005G002082P08LogY
  have hBridge8 : (q11EdgeS005G002082P08LogY ^ 2) = N3.frac (21343285775170338531601) (1551531921470447461574929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082P08LogH1 = N3.frac (964121938039933191906200943520756614335583959967926264188522559798238694653280472562722732810996101) (2868455124533142780503949855783772465674478724766794199192316278089642140825047102604103324575282095) := by simp only [q11EdgeS005G002082P08LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G002082P08LogH2 = N3.frac (373430311816893721334594510184874028027052351300217780445864843344408671136) (1848788983867373938519084728495259572562265474942735677884835751820316709055) := by simp only [q11EdgeS005G002082P08LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1551531921470447461574929 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1848788983867373938519084728495259572562265474942735677884835751820316709055 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2868455124533142780503949855783772465674478724766794199192316278089642140825047102604103324575282095 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (21343285775170338531601 : Int) * (373430311816893721334594510184874028027052351300217780445864843344408671136 : Int) * (2868455124533142780503949855783772465674478724766794199192316278089642140825047102604103324575282095 : Int) = (7970229862218931738217658259499125777424385045661531124417133768357981044931438361354957952568736 : Int) * 1551531921470447461574929 * 1848788983867373938519084728495259572562265474942735677884835751820316709055 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G002082P08LogY ^ 2) * q11EdgeS005G002082P08LogH2) = N3.frac (7970229862218931738217658259499125777424385045661531124417133768357981044931438361354957952568736) (2868455124533142780503949855783772465674478724766794199192316278089642140825047102604103324575282095) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2868455124533142780503949855783772465674478724766794199192316278089642140825047102604103324575282095 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2868455124533142780503949855783772465674478724766794199192316278089642140825047102604103324575282095 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2868455124533142780503949855783772465674478724766794199192316278089642140825047102604103324575282095 + (7970229862218931738217658259499125777424385045661531124417133768357981044931438361354957952568736 : Int) * 3) * (2868455124533142780503949855783772465674478724766794199192316278089642140825047102604103324575282095 : Int) = (964121938039933191906200943520756614335583959967926264188522559798238694653280472562722732810996101 : Int) * 3 * 2868455124533142780503949855783772465674478724766794199192316278089642140825047102604103324575282095 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G002082P08LogY ^ 2) * q11EdgeS005G002082P08LogH2)) = N3.frac (964121938039933191906200943520756614335583959967926264188522559798238694653280472562722732810996101) (2868455124533142780503949855783772465674478724766794199192316278089642140825047102604103324575282095) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2868455124533142780503949855783772465674478724766794199192316278089642140825047102604103324575282095 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2868455124533142780503949855783772465674478724766794199192316278089642140825047102604103324575282095 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (964121938039933191906200943520756614335583959967926264188522559798238694653280472562722732810996101 : Int) * 2868455124533142780503949855783772465674478724766794199192316278089642140825047102604103324575282095 = (964121938039933191906200943520756614335583959967926264188522559798238694653280472562722732810996101 : Int) * 2868455124533142780503949855783772465674478724766794199192316278089642140825047102604103324575282095 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G002082P08LogY ^ 2) * q11EdgeS005G002082P08LogH2)) = q11EdgeS005G002082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G002082P08LogY ^ 2) 1 4 q11EdgeS005G002082P08LogH2 q11EdgeS005G002082P08LogH1 q11EdgeS005G002082P08LogH2_exact hBridge32
theorem q11EdgeS005G002082P08LogH0_exact : hsum (q11EdgeS005G002082P08LogY ^ 2) 0 6 = q11EdgeS005G002082P08LogH0 := by
  have hBridge1 : q11EdgeS005G002082P08LogY = N3.frac (146093414551) (1245605042327) := by simp only [q11EdgeS005G002082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1245605042327 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1245605042327 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1551531921470447461574929 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (146093414551 : Int) * (146093414551 : Int) * (1551531921470447461574929 : Int) = (21343285775170338531601 : Int) * 1245605042327 * 1245605042327 := by decide +kernel
  have hBridge6 : (q11EdgeS005G002082P08LogY * q11EdgeS005G002082P08LogY) = N3.frac (21343285775170338531601) (1551531921470447461574929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P08LogY ^ 2) = (q11EdgeS005G002082P08LogY * q11EdgeS005G002082P08LogY) := pow_two q11EdgeS005G002082P08LogY
  have hBridge8 : (q11EdgeS005G002082P08LogY ^ 2) = N3.frac (21343285775170338531601) (1551531921470447461574929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082P08LogH0 = N3.frac (4471077221064356042972760531819295796342809441251083211096017221050701596166840760375582831372672341259160670460163630883956) (4450499691018658678380788535563148210071977844625231169367329650254994346840519137014376254668684340853429380246253154596255) := by simp only [q11EdgeS005G002082P08LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G002082P08LogH1 = N3.frac (964121938039933191906200943520756614335583959967926264188522559798238694653280472562722732810996101) (2868455124533142780503949855783772465674478724766794199192316278089642140825047102604103324575282095) := by simp only [q11EdgeS005G002082P08LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1551531921470447461574929 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2868455124533142780503949855783772465674478724766794199192316278089642140825047102604103324575282095 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4450499691018658678380788535563148210071977844625231169367329650254994346840519137014376254668684340853429380246253154596255 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (21343285775170338531601 : Int) * (964121938039933191906200943520756614335583959967926264188522559798238694653280472562722732810996101 : Int) * (4450499691018658678380788535563148210071977844625231169367329650254994346840519137014376254668684340853429380246253154596255 : Int) = (20577530045697364591971996256147586270831596625852041728687570795707249326321623361206576703988000405731290213910476287701 : Int) * 1551531921470447461574929 * 2868455124533142780503949855783772465674478724766794199192316278089642140825047102604103324575282095 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G002082P08LogY ^ 2) * q11EdgeS005G002082P08LogH1) = N3.frac (20577530045697364591971996256147586270831596625852041728687570795707249326321623361206576703988000405731290213910476287701) (4450499691018658678380788535563148210071977844625231169367329650254994346840519137014376254668684340853429380246253154596255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4450499691018658678380788535563148210071977844625231169367329650254994346840519137014376254668684340853429380246253154596255 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (4450499691018658678380788535563148210071977844625231169367329650254994346840519137014376254668684340853429380246253154596255 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 4450499691018658678380788535563148210071977844625231169367329650254994346840519137014376254668684340853429380246253154596255 + (20577530045697364591971996256147586270831596625852041728687570795707249326321623361206576703988000405731290213910476287701 : Int) * 1) * (4450499691018658678380788535563148210071977844625231169367329650254994346840519137014376254668684340853429380246253154596255 : Int) = (4471077221064356042972760531819295796342809441251083211096017221050701596166840760375582831372672341259160670460163630883956 : Int) * 1 * 4450499691018658678380788535563148210071977844625231169367329650254994346840519137014376254668684340853429380246253154596255 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G002082P08LogY ^ 2) * q11EdgeS005G002082P08LogH1)) = N3.frac (4471077221064356042972760531819295796342809441251083211096017221050701596166840760375582831372672341259160670460163630883956) (4450499691018658678380788535563148210071977844625231169367329650254994346840519137014376254668684340853429380246253154596255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4450499691018658678380788535563148210071977844625231169367329650254994346840519137014376254668684340853429380246253154596255 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4450499691018658678380788535563148210071977844625231169367329650254994346840519137014376254668684340853429380246253154596255 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4471077221064356042972760531819295796342809441251083211096017221050701596166840760375582831372672341259160670460163630883956 : Int) * 4450499691018658678380788535563148210071977844625231169367329650254994346840519137014376254668684340853429380246253154596255 = (4471077221064356042972760531819295796342809441251083211096017221050701596166840760375582831372672341259160670460163630883956 : Int) * 4450499691018658678380788535563148210071977844625231169367329650254994346840519137014376254668684340853429380246253154596255 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G002082P08LogY ^ 2) * q11EdgeS005G002082P08LogH1)) = q11EdgeS005G002082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G002082P08LogY ^ 2) 0 5 q11EdgeS005G002082P08LogH1 q11EdgeS005G002082P08LogH0 q11EdgeS005G002082P08LogH1_exact hBridge32
theorem q11EdgeS005G002082P08LogP0_exact : (q11EdgeS005G002082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G002082P08LogP0 := by
  have hBridge1 : q11EdgeS005G002082P08LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G002082P08LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G002082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G002082P08LogP1_exact : (q11EdgeS005G002082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G002082P08LogP1 := by
  have hBridge1 : q11EdgeS005G002082P08LogP1 = N3.frac (21343285775170338531601) (1551531921470447461574929) := by simp only [q11EdgeS005G002082P08LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G002082P08LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G002082P08LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G002082P08LogY = N3.frac (146093414551) (1245605042327) := by simp only [q11EdgeS005G002082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1245605042327 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1245605042327 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1551531921470447461574929 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (146093414551 : Int) * (146093414551 : Int) * (1551531921470447461574929 : Int) = (21343285775170338531601 : Int) * 1245605042327 * 1245605042327 := by decide +kernel
  have hBridge8 : (q11EdgeS005G002082P08LogY * q11EdgeS005G002082P08LogY) = N3.frac (21343285775170338531601) (1551531921470447461574929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082P08LogY ^ 2) = (q11EdgeS005G002082P08LogY * q11EdgeS005G002082P08LogY) := pow_two q11EdgeS005G002082P08LogY
  have hBridge10 : (q11EdgeS005G002082P08LogY ^ 2) = N3.frac (21343285775170338531601) (1551531921470447461574929) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1551531921470447461574929 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1551531921470447461574929 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (21343285775170338531601 : Int) * (1551531921470447461574929 : Int) = (21343285775170338531601 : Int) * 1 * 1551531921470447461574929 := by decide +kernel
  have hBridge15 : (q11EdgeS005G002082P08LogP0 * (q11EdgeS005G002082P08LogY ^ 2)) = N3.frac (21343285775170338531601) (1551531921470447461574929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1551531921470447461574929 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1551531921470447461574929 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (21343285775170338531601 : Int) * 1551531921470447461574929 = (21343285775170338531601 : Int) * 1551531921470447461574929 := by decide +kernel
  have hBridge19 : (q11EdgeS005G002082P08LogP0 * (q11EdgeS005G002082P08LogY ^ 2)) = q11EdgeS005G002082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082P08LogY ^ 2) 0 q11EdgeS005G002082P08LogP0 q11EdgeS005G002082P08LogP1 q11EdgeS005G002082P08LogP0_exact hBridge19
theorem q11EdgeS005G002082P08LogP2_exact : (q11EdgeS005G002082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G002082P08LogP2 := by
  have hBridge1 : q11EdgeS005G002082P08LogP2 = N3.frac (455535847680588518541937037766897984875623201) (2407251303341778748795167367719512297941081355041) := by simp only [q11EdgeS005G002082P08LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G002082P08LogP1 = N3.frac (21343285775170338531601) (1551531921470447461574929) := by simp only [q11EdgeS005G002082P08LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G002082P08LogY = N3.frac (146093414551) (1245605042327) := by simp only [q11EdgeS005G002082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1245605042327 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1245605042327 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1551531921470447461574929 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (146093414551 : Int) * (146093414551 : Int) * (1551531921470447461574929 : Int) = (21343285775170338531601 : Int) * 1245605042327 * 1245605042327 := by decide +kernel
  have hBridge8 : (q11EdgeS005G002082P08LogY * q11EdgeS005G002082P08LogY) = N3.frac (21343285775170338531601) (1551531921470447461574929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082P08LogY ^ 2) = (q11EdgeS005G002082P08LogY * q11EdgeS005G002082P08LogY) := pow_two q11EdgeS005G002082P08LogY
  have hBridge10 : (q11EdgeS005G002082P08LogY ^ 2) = N3.frac (21343285775170338531601) (1551531921470447461574929) := hBridge9.trans hBridge8
  have hInt11 : (1551531921470447461574929 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1551531921470447461574929 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2407251303341778748795167367719512297941081355041 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (21343285775170338531601 : Int) * (21343285775170338531601 : Int) * (2407251303341778748795167367719512297941081355041 : Int) = (455535847680588518541937037766897984875623201 : Int) * 1551531921470447461574929 * 1551531921470447461574929 := by decide +kernel
  have hBridge15 : (q11EdgeS005G002082P08LogP1 * (q11EdgeS005G002082P08LogY ^ 2)) = N3.frac (455535847680588518541937037766897984875623201) (2407251303341778748795167367719512297941081355041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2407251303341778748795167367719512297941081355041 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2407251303341778748795167367719512297941081355041 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (455535847680588518541937037766897984875623201 : Int) * 2407251303341778748795167367719512297941081355041 = (455535847680588518541937037766897984875623201 : Int) * 2407251303341778748795167367719512297941081355041 := by decide +kernel
  have hBridge19 : (q11EdgeS005G002082P08LogP1 * (q11EdgeS005G002082P08LogY ^ 2)) = q11EdgeS005G002082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082P08LogY ^ 2) 1 q11EdgeS005G002082P08LogP1 q11EdgeS005G002082P08LogP2 q11EdgeS005G002082P08LogP1_exact hBridge19
theorem q11EdgeS005G002082P08LogP3_exact : (q11EdgeS005G002082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G002082P08LogP3 := by
  have hBridge1 : q11EdgeS005G002082P08LogP3 = N3.frac (9722631777881266978809976769035805043023462893031745337678107274801) (3734927240136108966705221673727797116287404999884314500777445963273367089) := by simp only [q11EdgeS005G002082P08LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G002082P08LogP2 = N3.frac (455535847680588518541937037766897984875623201) (2407251303341778748795167367719512297941081355041) := by simp only [q11EdgeS005G002082P08LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G002082P08LogY = N3.frac (146093414551) (1245605042327) := by simp only [q11EdgeS005G002082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1245605042327 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1245605042327 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1551531921470447461574929 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (146093414551 : Int) * (146093414551 : Int) * (1551531921470447461574929 : Int) = (21343285775170338531601 : Int) * 1245605042327 * 1245605042327 := by decide +kernel
  have hBridge8 : (q11EdgeS005G002082P08LogY * q11EdgeS005G002082P08LogY) = N3.frac (21343285775170338531601) (1551531921470447461574929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082P08LogY ^ 2) = (q11EdgeS005G002082P08LogY * q11EdgeS005G002082P08LogY) := pow_two q11EdgeS005G002082P08LogY
  have hBridge10 : (q11EdgeS005G002082P08LogY ^ 2) = N3.frac (21343285775170338531601) (1551531921470447461574929) := hBridge9.trans hBridge8
  have hInt11 : (2407251303341778748795167367719512297941081355041 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1551531921470447461574929 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3734927240136108966705221673727797116287404999884314500777445963273367089 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (455535847680588518541937037766897984875623201 : Int) * (21343285775170338531601 : Int) * (3734927240136108966705221673727797116287404999884314500777445963273367089 : Int) = (9722631777881266978809976769035805043023462893031745337678107274801 : Int) * 2407251303341778748795167367719512297941081355041 * 1551531921470447461574929 := by decide +kernel
  have hBridge15 : (q11EdgeS005G002082P08LogP2 * (q11EdgeS005G002082P08LogY ^ 2)) = N3.frac (9722631777881266978809976769035805043023462893031745337678107274801) (3734927240136108966705221673727797116287404999884314500777445963273367089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3734927240136108966705221673727797116287404999884314500777445963273367089 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3734927240136108966705221673727797116287404999884314500777445963273367089 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (9722631777881266978809976769035805043023462893031745337678107274801 : Int) * 3734927240136108966705221673727797116287404999884314500777445963273367089 = (9722631777881266978809976769035805043023462893031745337678107274801 : Int) * 3734927240136108966705221673727797116287404999884314500777445963273367089 := by decide +kernel
  have hBridge19 : (q11EdgeS005G002082P08LogP2 * (q11EdgeS005G002082P08LogY ^ 2)) = q11EdgeS005G002082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082P08LogY ^ 2) 2 q11EdgeS005G002082P08LogP2 q11EdgeS005G002082P08LogP3 q11EdgeS005G002082P08LogP2_exact hBridge19
theorem q11EdgeS005G002082P08LogP4_exact : (q11EdgeS005G002082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G002082P08LogP4 := by
  have hBridge1 : q11EdgeS005G002082P08LogP4 = N3.frac (207512908522072343968153718610738299265682419911706324187676857363082465947769558129486401) (5794858837440692485866565365219742354897936817710695351903669248665943718838478995159804696111681) := by simp only [q11EdgeS005G002082P08LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G002082P08LogP3 = N3.frac (9722631777881266978809976769035805043023462893031745337678107274801) (3734927240136108966705221673727797116287404999884314500777445963273367089) := by simp only [q11EdgeS005G002082P08LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G002082P08LogY = N3.frac (146093414551) (1245605042327) := by simp only [q11EdgeS005G002082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1245605042327 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1245605042327 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1551531921470447461574929 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (146093414551 : Int) * (146093414551 : Int) * (1551531921470447461574929 : Int) = (21343285775170338531601 : Int) * 1245605042327 * 1245605042327 := by decide +kernel
  have hBridge8 : (q11EdgeS005G002082P08LogY * q11EdgeS005G002082P08LogY) = N3.frac (21343285775170338531601) (1551531921470447461574929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082P08LogY ^ 2) = (q11EdgeS005G002082P08LogY * q11EdgeS005G002082P08LogY) := pow_two q11EdgeS005G002082P08LogY
  have hBridge10 : (q11EdgeS005G002082P08LogY ^ 2) = N3.frac (21343285775170338531601) (1551531921470447461574929) := hBridge9.trans hBridge8
  have hInt11 : (3734927240136108966705221673727797116287404999884314500777445963273367089 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1551531921470447461574929 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5794858837440692485866565365219742354897936817710695351903669248665943718838478995159804696111681 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9722631777881266978809976769035805043023462893031745337678107274801 : Int) * (21343285775170338531601 : Int) * (5794858837440692485866565365219742354897936817710695351903669248665943718838478995159804696111681 : Int) = (207512908522072343968153718610738299265682419911706324187676857363082465947769558129486401 : Int) * 3734927240136108966705221673727797116287404999884314500777445963273367089 * 1551531921470447461574929 := by decide +kernel
  have hBridge15 : (q11EdgeS005G002082P08LogP3 * (q11EdgeS005G002082P08LogY ^ 2)) = N3.frac (207512908522072343968153718610738299265682419911706324187676857363082465947769558129486401) (5794858837440692485866565365219742354897936817710695351903669248665943718838478995159804696111681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5794858837440692485866565365219742354897936817710695351903669248665943718838478995159804696111681 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5794858837440692485866565365219742354897936817710695351903669248665943718838478995159804696111681 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (207512908522072343968153718610738299265682419911706324187676857363082465947769558129486401 : Int) * 5794858837440692485866565365219742354897936817710695351903669248665943718838478995159804696111681 = (207512908522072343968153718610738299265682419911706324187676857363082465947769558129486401 : Int) * 5794858837440692485866565365219742354897936817710695351903669248665943718838478995159804696111681 := by decide +kernel
  have hBridge19 : (q11EdgeS005G002082P08LogP3 * (q11EdgeS005G002082P08LogY ^ 2)) = q11EdgeS005G002082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082P08LogY ^ 2) 3 q11EdgeS005G002082P08LogP3 q11EdgeS005G002082P08LogP4 q11EdgeS005G002082P08LogP3_exact hBridge19
theorem q11EdgeS005G002082P08LogP5_exact : (q11EdgeS005G002082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G002082P08LogP5 := by
  have hBridge1 : q11EdgeS005G002082P08LogP5 = N3.frac (4429007308623370376662304757606950998900133446176506784991342239386656150637669695159715861812151100766638258001) (8990908466704360966425835425380097394084803726515618523974403333848473427960644721241164150845826951219049253022733645649) := by simp only [q11EdgeS005G002082P08LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G002082P08LogP4 = N3.frac (207512908522072343968153718610738299265682419911706324187676857363082465947769558129486401) (5794858837440692485866565365219742354897936817710695351903669248665943718838478995159804696111681) := by simp only [q11EdgeS005G002082P08LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G002082P08LogY = N3.frac (146093414551) (1245605042327) := by simp only [q11EdgeS005G002082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1245605042327 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1245605042327 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1551531921470447461574929 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (146093414551 : Int) * (146093414551 : Int) * (1551531921470447461574929 : Int) = (21343285775170338531601 : Int) * 1245605042327 * 1245605042327 := by decide +kernel
  have hBridge8 : (q11EdgeS005G002082P08LogY * q11EdgeS005G002082P08LogY) = N3.frac (21343285775170338531601) (1551531921470447461574929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082P08LogY ^ 2) = (q11EdgeS005G002082P08LogY * q11EdgeS005G002082P08LogY) := pow_two q11EdgeS005G002082P08LogY
  have hBridge10 : (q11EdgeS005G002082P08LogY ^ 2) = N3.frac (21343285775170338531601) (1551531921470447461574929) := hBridge9.trans hBridge8
  have hInt11 : (5794858837440692485866565365219742354897936817710695351903669248665943718838478995159804696111681 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1551531921470447461574929 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8990908466704360966425835425380097394084803726515618523974403333848473427960644721241164150845826951219049253022733645649 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (207512908522072343968153718610738299265682419911706324187676857363082465947769558129486401 : Int) * (21343285775170338531601 : Int) * (8990908466704360966425835425380097394084803726515618523974403333848473427960644721241164150845826951219049253022733645649 : Int) = (4429007308623370376662304757606950998900133446176506784991342239386656150637669695159715861812151100766638258001 : Int) * 5794858837440692485866565365219742354897936817710695351903669248665943718838478995159804696111681 * 1551531921470447461574929 := by decide +kernel
  have hBridge15 : (q11EdgeS005G002082P08LogP4 * (q11EdgeS005G002082P08LogY ^ 2)) = N3.frac (4429007308623370376662304757606950998900133446176506784991342239386656150637669695159715861812151100766638258001) (8990908466704360966425835425380097394084803726515618523974403333848473427960644721241164150845826951219049253022733645649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8990908466704360966425835425380097394084803726515618523974403333848473427960644721241164150845826951219049253022733645649 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (8990908466704360966425835425380097394084803726515618523974403333848473427960644721241164150845826951219049253022733645649 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4429007308623370376662304757606950998900133446176506784991342239386656150637669695159715861812151100766638258001 : Int) * 8990908466704360966425835425380097394084803726515618523974403333848473427960644721241164150845826951219049253022733645649 = (4429007308623370376662304757606950998900133446176506784991342239386656150637669695159715861812151100766638258001 : Int) * 8990908466704360966425835425380097394084803726515618523974403333848473427960644721241164150845826951219049253022733645649 := by decide +kernel
  have hBridge19 : (q11EdgeS005G002082P08LogP4 * (q11EdgeS005G002082P08LogY ^ 2)) = q11EdgeS005G002082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082P08LogY ^ 2) 4 q11EdgeS005G002082P08LogP4 q11EdgeS005G002082P08LogP5 q11EdgeS005G002082P08LogP4_exact hBridge19
theorem q11EdgeS005G002082P08LogP6_exact : (q11EdgeS005G002082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G002082P08LogP6 := by
  have hBridge1 : q11EdgeS005G002082P08LogP6 = N3.frac (94529568688266646394173963046459479567806383095244174300561352249676901607276402819424065622127113608212651975967248182012038929589601) (13949681489110731774729696609706246731751650476967002591511583792524950020370263633982033615733103616846566335063990009061034648594952979348333921) := by simp only [q11EdgeS005G002082P08LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G002082P08LogP5 = N3.frac (4429007308623370376662304757606950998900133446176506784991342239386656150637669695159715861812151100766638258001) (8990908466704360966425835425380097394084803726515618523974403333848473427960644721241164150845826951219049253022733645649) := by simp only [q11EdgeS005G002082P08LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G002082P08LogY = N3.frac (146093414551) (1245605042327) := by simp only [q11EdgeS005G002082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1245605042327 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1245605042327 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1551531921470447461574929 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (146093414551 : Int) * (146093414551 : Int) * (1551531921470447461574929 : Int) = (21343285775170338531601 : Int) * 1245605042327 * 1245605042327 := by decide +kernel
  have hBridge8 : (q11EdgeS005G002082P08LogY * q11EdgeS005G002082P08LogY) = N3.frac (21343285775170338531601) (1551531921470447461574929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082P08LogY ^ 2) = (q11EdgeS005G002082P08LogY * q11EdgeS005G002082P08LogY) := pow_two q11EdgeS005G002082P08LogY
  have hBridge10 : (q11EdgeS005G002082P08LogY ^ 2) = N3.frac (21343285775170338531601) (1551531921470447461574929) := hBridge9.trans hBridge8
  have hInt11 : (8990908466704360966425835425380097394084803726515618523974403333848473427960644721241164150845826951219049253022733645649 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1551531921470447461574929 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (13949681489110731774729696609706246731751650476967002591511583792524950020370263633982033615733103616846566335063990009061034648594952979348333921 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4429007308623370376662304757606950998900133446176506784991342239386656150637669695159715861812151100766638258001 : Int) * (21343285775170338531601 : Int) * (13949681489110731774729696609706246731751650476967002591511583792524950020370263633982033615733103616846566335063990009061034648594952979348333921 : Int) = (94529568688266646394173963046459479567806383095244174300561352249676901607276402819424065622127113608212651975967248182012038929589601 : Int) * 8990908466704360966425835425380097394084803726515618523974403333848473427960644721241164150845826951219049253022733645649 * 1551531921470447461574929 := by decide +kernel
  have hBridge15 : (q11EdgeS005G002082P08LogP5 * (q11EdgeS005G002082P08LogY ^ 2)) = N3.frac (94529568688266646394173963046459479567806383095244174300561352249676901607276402819424065622127113608212651975967248182012038929589601) (13949681489110731774729696609706246731751650476967002591511583792524950020370263633982033615733103616846566335063990009061034648594952979348333921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13949681489110731774729696609706246731751650476967002591511583792524950020370263633982033615733103616846566335063990009061034648594952979348333921 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (13949681489110731774729696609706246731751650476967002591511583792524950020370263633982033615733103616846566335063990009061034648594952979348333921 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (94529568688266646394173963046459479567806383095244174300561352249676901607276402819424065622127113608212651975967248182012038929589601 : Int) * 13949681489110731774729696609706246731751650476967002591511583792524950020370263633982033615733103616846566335063990009061034648594952979348333921 = (94529568688266646394173963046459479567806383095244174300561352249676901607276402819424065622127113608212651975967248182012038929589601 : Int) * 13949681489110731774729696609706246731751650476967002591511583792524950020370263633982033615733103616846566335063990009061034648594952979348333921 := by decide +kernel
  have hBridge19 : (q11EdgeS005G002082P08LogP5 * (q11EdgeS005G002082P08LogY ^ 2)) = q11EdgeS005G002082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082P08LogY ^ 2) 5 q11EdgeS005G002082P08LogP5 q11EdgeS005G002082P08LogP6 q11EdgeS005G002082P08LogP5_exact hBridge19
def q11EdgeS005G002082P08LogPositive : QI := ⟨((129554798785 : Rat) / 549755813888), ((259109597575 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G002082P08LogPositive_exact : logPos q11EdgeS005G002082P08LogArgument q11EdgeS005G002082P08LogK = q11EdgeS005G002082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G002082P08LogArgument q11EdgeS005G002082P08LogK q11EdgeS005G002082P08LogDown q11EdgeS005G002082P08LogUp q11EdgeS005G002082P08LogY q11EdgeS005G002082P08LogH0 q11EdgeS005G002082P08LogP6 q11EdgeS005G002082P08LogPositive
    q11EdgeS005G002082P08LogDown_exact q11EdgeS005G002082P08LogUp_exact q11EdgeS005G002082P08LogY_exact q11EdgeS005G002082P08LogH0_exact q11EdgeS005G002082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G002082P08LogDown = N3.frac (695849228439) (549755813888) := by simp only [q11EdgeS005G002082P08LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G002082P08LogUp = N3.frac (1391698456879) (1099511627776) := by simp only [q11EdgeS005G002082P08LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G002082P08LogY = N3.frac (146093414551) (1245605042327) := by simp only [q11EdgeS005G002082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G002082P08LogH0 = N3.frac (4471077221064356042972760531819295796342809441251083211096017221050701596166840760375582831372672341259160670460163630883956) (4450499691018658678380788535563148210071977844625231169367329650254994346840519137014376254668684340853429380246253154596255) := by simp only [q11EdgeS005G002082P08LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G002082P08LogP6 = N3.frac (94529568688266646394173963046459479567806383095244174300561352249676901607276402819424065622127113608212651975967248182012038929589601) (13949681489110731774729696609706246731751650476967002591511583792524950020370263633982033615733103616846566335063990009061034648594952979348333921) := by simp only [q11EdgeS005G002082P08LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (695849228439 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G002082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (1245605042327 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 1245605042327 ≤ (146093414551 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G002082P08LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1245605042327 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4450499691018658678380788535563148210071977844625231169367329650254994346840519137014376254668684340853429380246253154596255 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (5543564856007596764831267983663771570988080250871017300171952354816834339739430558379445647104090289750137998484739538314025483870685385 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (146093414551 : Int) * (4471077221064356042972760531819295796342809441251083211096017221050701596166840760375582831372672341259160670460163630883956 : Int) * (5543564856007596764831267983663771570988080250871017300171952354816834339739430558379445647104090289750137998484739538314025483870685385 : Int) = (653194937946488036835881474775927606996001729408691179636446686939995152078199659765554077041966148724266301155851785258023130482843756 : Int) * 1245605042327 * 4450499691018658678380788535563148210071977844625231169367329650254994346840519137014376254668684340853429380246253154596255 := by decide +kernel
  have hBridge21 : (q11EdgeS005G002082P08LogY * q11EdgeS005G002082P08LogH0) = N3.frac (653194937946488036835881474775927606996001729408691179636446686939995152078199659765554077041966148724266301155851785258023130482843756) (5543564856007596764831267983663771570988080250871017300171952354816834339739430558379445647104090289750137998484739538314025483870685385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (5543564856007596764831267983663771570988080250871017300171952354816834339739430558379445647104090289750137998484739538314025483870685385 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (5543564856007596764831267983663771570988080250871017300171952354816834339739430558379445647104090289750137998484739538314025483870685385 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (653194937946488036835881474775927606996001729408691179636446686939995152078199659765554077041966148724266301155851785258023130482843756 : Int) * (5543564856007596764831267983663771570988080250871017300171952354816834339739430558379445647104090289750137998484739538314025483870685385 : Int) = (1306389875892976073671762949551855213992003458817382359272893373879990304156399319531108154083932297448532602311703570516046260965687512 : Int) * 1 * 5543564856007596764831267983663771570988080250871017300171952354816834339739430558379445647104090289750137998484739538314025483870685385 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G002082P08LogY * q11EdgeS005G002082P08LogH0)) = N3.frac (1306389875892976073671762949551855213992003458817382359272893373879990304156399319531108154083932297448532602311703570516046260965687512) (5543564856007596764831267983663771570988080250871017300171952354816834339739430558379445647104090289750137998484739538314025483870685385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1245605042327 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (13949681489110731774729696609706246731751650476967002591511583792524950020370263633982033615733103616846566335063990009061034648594952979348333921 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (17375793601691941441852127574517017859339820007214593001582105020798847556326861746018339817482769383797244050051994539489975176989529976919756230544134874167 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (146093414551 : Int) * (94529568688266646394173963046459479567806383095244174300561352249676901607276402819424065622127113608212651975967248182012038929589601 : Int) * (17375793601691941441852127574517017859339820007214593001582105020798847556326861746018339817482769383797244050051994539489975176989529976919756230544134874167 : Int) = (13810147465702168461290586134556959621323252239237425672659610106221184042321069715138185213999244126781684363288072477853385904613283879191684151 : Int) * 1245605042327 * 13949681489110731774729696609706246731751650476967002591511583792524950020370263633982033615733103616846566335063990009061034648594952979348333921 := by decide +kernel
  have hBridge31 : (q11EdgeS005G002082P08LogY * q11EdgeS005G002082P08LogP6) = N3.frac (13810147465702168461290586134556959621323252239237425672659610106221184042321069715138185213999244126781684363288072477853385904613283879191684151) (17375793601691941441852127574517017859339820007214593001582105020798847556326861746018339817482769383797244050051994539489975176989529976919756230544134874167) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1245605042327 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1245605042327 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1551531921470447461574929 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (146093414551 : Int) * (146093414551 : Int) * (1551531921470447461574929 : Int) = (21343285775170338531601 : Int) * 1245605042327 * 1245605042327 := by decide +kernel
  have hBridge36 : (q11EdgeS005G002082P08LogY * q11EdgeS005G002082P08LogY) = N3.frac (21343285775170338531601) (1551531921470447461574929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G002082P08LogY ^ 2) = (q11EdgeS005G002082P08LogY * q11EdgeS005G002082P08LogY) := pow_two q11EdgeS005G002082P08LogY
  have hBridge38 : (q11EdgeS005G002082P08LogY ^ 2) = N3.frac (21343285775170338531601) (1551531921470447461574929) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1551531921470447461574929 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1551531921470447461574929 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 1551531921470447461574929 - (21343285775170338531601 : Int) * 1) * (1551531921470447461574929 : Int) = (1530188635695277123043328 : Int) * 1 * 1551531921470447461574929 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G002082P08LogY ^ 2)) = N3.frac (1530188635695277123043328) (1551531921470447461574929) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (17375793601691941441852127574517017859339820007214593001582105020798847556326861746018339817482769383797244050051994539489975176989529976919756230544134874167 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1551531921470447461574929 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (17136767563439494682215427644684358900833178579298477014864637843957028867634302273000144229009038752477551422526129339347496770345392503995884059971911942144 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (1530188635695277123043328 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (13810147465702168461290586134556959621323252239237425672659610106221184042321069715138185213999244126781684363288072477853385904613283879191684151 : Int) * 1551531921470447461574929 * (17136767563439494682215427644684358900833178579298477014864637843957028867634302273000144229009038752477551422526129339347496770345392503995884059971911942144 : Int) = (13810147465702168461290586134556959621323252239237425672659610106221184042321069715138185213999244126781684363288072477853385904613283879191684151 : Int) * 17375793601691941441852127574517017859339820007214593001582105020798847556326861746018339817482769383797244050051994539489975176989529976919756230544134874167 * (1530188635695277123043328 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G002082P08LogY * q11EdgeS005G002082P08LogP6) / ((1 : Rat) - (q11EdgeS005G002082P08LogY ^ 2))) = N3.frac (13810147465702168461290586134556959621323252239237425672659610106221184042321069715138185213999244126781684363288072477853385904613283879191684151) (17136767563439494682215427644684358900833178579298477014864637843957028867634302273000144229009038752477551422526129339347496770345392503995884059971911942144) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (17136767563439494682215427644684358900833178579298477014864637843957028867634302273000144229009038752477551422526129339347496770345392503995884059971911942144 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (8568383781719747341107713822342179450416589289649238507432318921978514433817151136500072114504519376238775711263064669673748385172696251997942029985955971072 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (13810147465702168461290586134556959621323252239237425672659610106221184042321069715138185213999244126781684363288072477853385904613283879191684151 : Int) * (8568383781719747341107713822342179450416589289649238507432318921978514433817151136500072114504519376238775711263064669673748385172696251997942029985955971072 : Int) = (13810147465702168461290586134556959621323252239237425672659610106221184042321069715138185213999244126781684363288072477853385904613283879191684151 : Int) * 1 * 17136767563439494682215427644684358900833178579298477014864637843957028867634302273000144229009038752477551422526129339347496770345392503995884059971911942144 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G002082P08LogY * q11EdgeS005G002082P08LogP6) / ((1 : Rat) - (q11EdgeS005G002082P08LogY ^ 2)))) = N3.frac (13810147465702168461290586134556959621323252239237425672659610106221184042321069715138185213999244126781684363288072477853385904613283879191684151) (8568383781719747341107713822342179450416589289649238507432318921978514433817151136500072114504519376238775711263064669673748385172696251997942029985955971072) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS005G002082P08LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G002082P08LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS005G002082P08LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G002082P08LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1391698456879 : Int) * 549755813888 - (695849228439 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge70 : (q11EdgeS005G002082P08LogUp - q11EdgeS005G002082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1391698456878 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (695849228439 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 549755813888 * (1391698456878 : Int) = (1 : Int) * 1099511627776 * (695849228439 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G002082P08LogUp - q11EdgeS005G002082P08LogDown) / q11EdgeS005G002082P08LogDown) = N3.frac (1) (1391698456878) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (5543564856007596764831267983663771570988080250871017300171952354816834339739430558379445647104090289750137998484739538314025483870685385 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (8568383781719747341107713822342179450416589289649238507432318921978514433817151136500072114504519376238775711263064669673748385172696251997942029985955971072 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (1413783323983758311282772780686459609318737232792124353726332622126454881579829937522511898893245697079397992358405670496168483553494881579660434947682735226880 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((1306389875892976073671762949551855213992003458817382359272893373879990304156399319531108154083932297448532602311703570516046260965687512 : Int) * 8568383781719747341107713822342179450416589289649238507432318921978514433817151136500072114504519376238775711263064669673748385172696251997942029985955971072 - (13810147465702168461290586134556959621323252239237425672659610106221184042321069715138185213999244126781684363288072477853385904613283879191684151 : Int) * 5543564856007596764831267983663771570988080250871017300171952354816834339739430558379445647104090289750137998484739538314025483870685385) * (1413783323983758311282772780686459609318737232792124353726332622126454881579829937522511898893245697079397992358405670496168483553494881579660434947682735226880 : Int) = (333170490310853902125367993332446628094217243518838549909411227978647203844129243185260974689718381732214306032629045077292385040175010956784772735851586201741 : Int) * 5543564856007596764831267983663771570988080250871017300171952354816834339739430558379445647104090289750137998484739538314025483870685385 * 8568383781719747341107713822342179450416589289649238507432318921978514433817151136500072114504519376238775711263064669673748385172696251997942029985955971072 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G002082P08LogY * q11EdgeS005G002082P08LogH0)) - ((2 : Rat) * ((q11EdgeS005G002082P08LogY * q11EdgeS005G002082P08LogP6) / ((1 : Rat) - (q11EdgeS005G002082P08LogY ^ 2))))) = N3.frac (333170490310853902125367993332446628094217243518838549909411227978647203844129243185260974689718381732214306032629045077292385040175010956784772735851586201741) (1413783323983758311282772780686459609318737232792124353726332622126454881579829937522511898893245697079397992358405670496168483553494881579660434947682735226880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G002082P08LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1413783323983758311282772780686459609318737232792124353726332622126454881579829937522511898893245697079397992358405670496168483553494881579660434947682735226880 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1413783323983758311282772780686459609318737232792124353726332622126454881579829937522511898893245697079397992358405670496168483553494881579660434947682735226880 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((333170490310853902125367993332446628094217243518838549909411227978647203844129243185260974689718381732214306032629045077292385040175010956784772735851586201741 : Int) * 1 + (0 : Int) * 1413783323983758311282772780686459609318737232792124353726332622126454881579829937522511898893245697079397992358405670496168483553494881579660434947682735226880) * (1413783323983758311282772780686459609318737232792124353726332622126454881579829937522511898893245697079397992358405670496168483553494881579660434947682735226880 : Int) = (333170490310853902125367993332446628094217243518838549909411227978647203844129243185260974689718381732214306032629045077292385040175010956784772735851586201741 : Int) * 1413783323983758311282772780686459609318737232792124353726332622126454881579829937522511898893245697079397992358405670496168483553494881579660434947682735226880 * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G002082P08LogY * q11EdgeS005G002082P08LogH0)) - ((2 : Rat) * ((q11EdgeS005G002082P08LogY * q11EdgeS005G002082P08LogP6) / ((1 : Rat) - (q11EdgeS005G002082P08LogY ^ 2))))) + ((q11EdgeS005G002082P08LogK : Rat) * L2.lo)) = N3.frac (333170490310853902125367993332446628094217243518838549909411227978647203844129243185260974689718381732214306032629045077292385040175010956784772735851586201741) (1413783323983758311282772780686459609318737232792124353726332622126454881579829937522511898893245697079397992358405670496168483553494881579660434947682735226880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (5543564856007596764831267983663771570988080250871017300171952354816834339739430558379445647104090289750137998484739538314025483870685385 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (8568383781719747341107713822342179450416589289649238507432318921978514433817151136500072114504519376238775711263064669673748385172696251997942029985955971072 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (1413783323983758311282772780686459609318737232792124353726332622126454881579829937522511898893245697079397992358405670496168483553494881579660434947682735226880 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((1306389875892976073671762949551855213992003458817382359272893373879990304156399319531108154083932297448532602311703570516046260965687512 : Int) * 8568383781719747341107713822342179450416589289649238507432318921978514433817151136500072114504519376238775711263064669673748385172696251997942029985955971072 + (13810147465702168461290586134556959621323252239237425672659610106221184042321069715138185213999244126781684363288072477853385904613283879191684151 : Int) * 5543564856007596764831267983663771570988080250871017300171952354816834339739430558379445647104090289750137998484739538314025483870685385) * (1413783323983758311282772780686459609318737232792124353726332622126454881579829937522511898893245697079397992358405670496168483553494881579660434947682735226880 : Int) = (333170490315411250789049708924672521518621040193875223148359578450624875179182233919226927695713982852834056594467000917177448957866628305307156415984841971571 : Int) * 5543564856007596764831267983663771570988080250871017300171952354816834339739430558379445647104090289750137998484739538314025483870685385 * 8568383781719747341107713822342179450416589289649238507432318921978514433817151136500072114504519376238775711263064669673748385172696251997942029985955971072 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G002082P08LogY * q11EdgeS005G002082P08LogH0)) + ((2 : Rat) * ((q11EdgeS005G002082P08LogY * q11EdgeS005G002082P08LogP6) / ((1 : Rat) - (q11EdgeS005G002082P08LogY ^ 2))))) = N3.frac (333170490315411250789049708924672521518621040193875223148359578450624875179182233919226927695713982852834056594467000917177448957866628305307156415984841971571) (1413783323983758311282772780686459609318737232792124353726332622126454881579829937522511898893245697079397992358405670496168483553494881579660434947682735226880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1413783323983758311282772780686459609318737232792124353726332622126454881579829937522511898893245697079397992358405670496168483553494881579660434947682735226880 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1391698456878 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1413783323983758311282772780686459609318737232792124353726332622126454881579829937522511898893245697079397992358405670496168483553494881579660434947682735226880 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((333170490315411250789049708924672521518621040193875223148359578450624875179182233919226927695713982852834056594467000917177448957866628305307156415984841971571 : Int) * 1391698456878 + (1 : Int) * 1413783323983758311282772780686459609318737232792124353726332622126454881579829937522511898893245697079397992358405670496168483553494881579660434947682735226880) * (1413783323983758311282772780686459609318737232792124353726332622126454881579829937522511898893245697079397992358405670496168483553494881579660434947682735226880 : Int) = (333170490316427119792134832219926098007071078003257979290580996896213728535572996225762633611869832999518712590298809203683213389744468451710790302776529180531 : Int) * 1413783323983758311282772780686459609318737232792124353726332622126454881579829937522511898893245697079397992358405670496168483553494881579660434947682735226880 * 1391698456878 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G002082P08LogY * q11EdgeS005G002082P08LogH0)) + ((2 : Rat) * ((q11EdgeS005G002082P08LogY * q11EdgeS005G002082P08LogP6) / ((1 : Rat) - (q11EdgeS005G002082P08LogY ^ 2))))) + ((q11EdgeS005G002082P08LogUp - q11EdgeS005G002082P08LogDown) / q11EdgeS005G002082P08LogDown)) = N3.frac (333170490316427119792134832219926098007071078003257979290580996896213728535572996225762633611869832999518712590298809203683213389744468451710790302776529180531) (1413783323983758311282772780686459609318737232792124353726332622126454881579829937522511898893245697079397992358405670496168483553494881579660434947682735226880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G002082P08LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1413783323983758311282772780686459609318737232792124353726332622126454881579829937522511898893245697079397992358405670496168483553494881579660434947682735226880 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1413783323983758311282772780686459609318737232792124353726332622126454881579829937522511898893245697079397992358405670496168483553494881579660434947682735226880 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((333170490316427119792134832219926098007071078003257979290580996896213728535572996225762633611869832999518712590298809203683213389744468451710790302776529180531 : Int) * 1 + (0 : Int) * 1413783323983758311282772780686459609318737232792124353726332622126454881579829937522511898893245697079397992358405670496168483553494881579660434947682735226880) * (1413783323983758311282772780686459609318737232792124353726332622126454881579829937522511898893245697079397992358405670496168483553494881579660434947682735226880 : Int) = (333170490316427119792134832219926098007071078003257979290580996896213728535572996225762633611869832999518712590298809203683213389744468451710790302776529180531 : Int) * 1413783323983758311282772780686459609318737232792124353726332622126454881579829937522511898893245697079397992358405670496168483553494881579660434947682735226880 * 1 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G002082P08LogY * q11EdgeS005G002082P08LogH0)) + ((2 : Rat) * ((q11EdgeS005G002082P08LogY * q11EdgeS005G002082P08LogP6) / ((1 : Rat) - (q11EdgeS005G002082P08LogY ^ 2))))) + ((q11EdgeS005G002082P08LogUp - q11EdgeS005G002082P08LogDown) / q11EdgeS005G002082P08LogDown)) + ((q11EdgeS005G002082P08LogK : Rat) * L2.hi)) = N3.frac (333170490316427119792134832219926098007071078003257979290580996896213728535572996225762633611869832999518712590298809203683213389744468451710790302776529180531) (1413783323983758311282772780686459609318737232792124353726332622126454881579829937522511898893245697079397992358405670496168483553494881579660434947682735226880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1413783323983758311282772780686459609318737232792124353726332622126454881579829937522511898893245697079397992358405670496168483553494881579660434947682735226880 : Nat) := by decide +kernel
  have hInt113 : (259109597570 : Int) * 1413783323983758311282772780686459609318737232792124353726332622126454881579829937522511898893245697079397992358405670496168483553494881579660434947682735226880 ≤ (333170490310853902125367993332446628094217243518838549909411227978647203844129243185260974689718381732214306032629045077292385040175010956784772735851586201741 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (333170490310853902125367993332446628094217243518838549909411227978647203844129243185260974689718381732214306032629045077292385040175010956784772735851586201741 : Int) * 1099511627776 < ((259109597570 : Int)+1) * 1413783323983758311282772780686459609318737232792124353726332622126454881579829937522511898893245697079397992358405670496168483553494881579660434947682735226880 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G002082P08LogY * q11EdgeS005G002082P08LogH0)) - ((2 : Rat) * ((q11EdgeS005G002082P08LogY * q11EdgeS005G002082P08LogP6) / ((1 : Rat) - (q11EdgeS005G002082P08LogY ^ 2))))) + ((q11EdgeS005G002082P08LogK : Rat) * L2.lo))) = N3.frac (259109597570) 1099511627776 := root129_rdn_cert (259109597570 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1413783323983758311282772780686459609318737232792124353726332622126454881579829937522511898893245697079397992358405670496168483553494881579660434947682735226880 : Nat) := by decide +kernel
  have hInt117 : ((259109597575 : Int)-1) * 1413783323983758311282772780686459609318737232792124353726332622126454881579829937522511898893245697079397992358405670496168483553494881579660434947682735226880 < (333170490316427119792134832219926098007071078003257979290580996896213728535572996225762633611869832999518712590298809203683213389744468451710790302776529180531 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (333170490316427119792134832219926098007071078003257979290580996896213728535572996225762633611869832999518712590298809203683213389744468451710790302776529180531 : Int) * 1099511627776 ≤ (259109597575 : Int) * 1413783323983758311282772780686459609318737232792124353726332622126454881579829937522511898893245697079397992358405670496168483553494881579660434947682735226880 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G002082P08LogY * q11EdgeS005G002082P08LogH0)) + ((2 : Rat) * ((q11EdgeS005G002082P08LogY * q11EdgeS005G002082P08LogP6) / ((1 : Rat) - (q11EdgeS005G002082P08LogY ^ 2))))) + ((q11EdgeS005G002082P08LogUp - q11EdgeS005G002082P08LogDown) / q11EdgeS005G002082P08LogDown)) + ((q11EdgeS005G002082P08LogK : Rat) * L2.hi))) = N3.frac (259109597575) 1099511627776 := root129_rup_cert (259109597575 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G002082P08LogPositive.lo = N3.frac (129554798785) (549755813888) := by simp only [q11EdgeS005G002082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G002082P08LogPositive.hi = N3.frac (259109597575) (1099511627776) := by simp only [q11EdgeS005G002082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (259109597570 : Int) * 549755813888 = (129554798785 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G002082P08LogY * q11EdgeS005G002082P08LogH0)) - ((2 : Rat) * ((q11EdgeS005G002082P08LogY * q11EdgeS005G002082P08LogP6) / ((1 : Rat) - (q11EdgeS005G002082P08LogY ^ 2))))) + ((q11EdgeS005G002082P08LogK : Rat) * L2.lo))) = q11EdgeS005G002082P08LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (259109597575 : Int) * 1099511627776 = (259109597575 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G002082P08LogY * q11EdgeS005G002082P08LogH0)) + ((2 : Rat) * ((q11EdgeS005G002082P08LogY * q11EdgeS005G002082P08LogP6) / ((1 : Rat) - (q11EdgeS005G002082P08LogY ^ 2))))) + ((q11EdgeS005G002082P08LogUp - q11EdgeS005G002082P08LogDown) / q11EdgeS005G002082P08LogDown)) + ((q11EdgeS005G002082P08LogK : Rat) * L2.hi))) = q11EdgeS005G002082P08LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G002082P08LogValue : QI := ⟨((129554798785 : Rat) / 549755813888), ((259109597575 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G002082P08LogValue_exact : logI q11EdgeS005G002082P08LogArgument = q11EdgeS005G002082P08LogValue := by
  refine q11LogI082_exact q11EdgeS005G002082P08LogArgument q11EdgeS005G002082P08LogK q11EdgeS005G002082P08LogPositive q11EdgeS005G002082P08LogValue q11EdgeS005G002082P08LogK_exact q11EdgeS005G002082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G002082P08LogArgument = N3.frac (308140699973981610071997096477909853999441) (243446618006775326481245492220636025000000) := by simp only [q11EdgeS005G002082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (243446618006775326481245492220636025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 243446618006775326481245492220636025000000 < (308140699973981610071997096477909853999441 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G002082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G002082P08LogPositive.lo = N3.frac (129554798785) (549755813888) := by simp only [q11EdgeS005G002082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G002082P08LogPositive.hi = N3.frac (259109597575) (1099511627776) := by simp only [q11EdgeS005G002082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G002082P08LogValue.lo = N3.frac (129554798785) (549755813888) := by simp only [q11EdgeS005G002082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G002082P08LogValue.hi = N3.frac (259109597575) (1099511627776) := by simp only [q11EdgeS005G002082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (129554798785 : Int) * 549755813888 = (129554798785 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G002082P08LogPositive.lo = q11EdgeS005G002082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (259109597575 : Int) * 1099511627776 = (259109597575 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G002082P08LogPositive.hi = q11EdgeS005G002082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G002082P08AtanMagnitude : Rat := ((108074480916456815479 : Rat) / 544481961637500000000)
def q11EdgeS005G002082P08AtanReduced : Rat := ((108074480916456815479 : Rat) / 544481961637500000000)
def q11EdgeS005G002082P08AtanRatio : Rat := ((-112184037971672738084 : Rat) / 2286002327466456815479)
def q11EdgeS005G002082P08AtanDown : Rat := ((-53957799045 : Rat) / 1099511627776)
def q11EdgeS005G002082P08AtanUp : Rat := ((-13489449761 : Rat) / 274877906944)
def q11EdgeS005G002082P08AtanIndex : Nat := 1
theorem q11EdgeS005G002082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G002082P08AtanArgument = q11EdgeS005G002082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS005G002082P08AtanArgument = N3.frac (108074480916456815479) (544481961637500000000) := by simp only [q11EdgeS005G002082P08AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (544481961637500000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 544481961637500000000 ≤ (108074480916456815479 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G002082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G002082P08AtanMagnitude = N3.frac (108074480916456815479) (544481961637500000000) := by simp only [q11EdgeS005G002082P08AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (544481961637500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (544481961637500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (108074480916456815479 : Int) * 544481961637500000000 = (108074480916456815479 : Int) * 544481961637500000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G002082P08AtanArgument = q11EdgeS005G002082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G002082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS005G002082P08AtanMagnitude = q11EdgeS005G002082P08AtanReduced := by
  have hBridge1 : q11EdgeS005G002082P08AtanMagnitude = N3.frac (108074480916456815479) (544481961637500000000) := by simp only [q11EdgeS005G002082P08AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (544481961637500000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (108074480916456815479 : Int) * 1 ≤ (1 : Int) * 544481961637500000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G002082P08AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G002082P08AtanReduced = N3.frac (108074480916456815479) (544481961637500000000) := by simp only [q11EdgeS005G002082P08AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (544481961637500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (544481961637500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (108074480916456815479 : Int) * 544481961637500000000 = (108074480916456815479 : Int) * 544481961637500000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G002082P08AtanMagnitude = q11EdgeS005G002082P08AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G002082P08AtanIndex_exact : atIdx q11EdgeS005G002082P08AtanReduced = q11EdgeS005G002082P08AtanIndex := by
  have hBridge1 : q11EdgeS005G002082P08AtanReduced = N3.frac (108074480916456815479) (544481961637500000000) := by simp only [q11EdgeS005G002082P08AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (544481961637500000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 544481961637500000000 ≤ (108074480916456815479 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G002082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (544481961637500000000 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (108074480916456815479 : Int) * 8 < (3 : Int) * 544481961637500000000 := by decide +kernel
  have hBridge25 : q11EdgeS005G002082P08AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G002082P08AtanIndex]
theorem q11EdgeS005G002082P08AtanRatio_exact : (q11EdgeS005G002082P08AtanReduced - (q11EdgeS005G002082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS005G002082P08AtanReduced * ((q11EdgeS005G002082P08AtanIndex : Rat) / 4)) = q11EdgeS005G002082P08AtanRatio := by
  have hBridge1 : q11EdgeS005G002082P08AtanReduced = N3.frac (108074480916456815479) (544481961637500000000) := by simp only [q11EdgeS005G002082P08AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G002082P08AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G002082P08AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G002082P08AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G002082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (544481961637500000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (544481961637500000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((108074480916456815479 : Int) * 4 - (1 : Int) * 544481961637500000000) * (544481961637500000000 : Int) = (-28046009492918184521 : Int) * 544481961637500000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G002082P08AtanReduced - ((q11EdgeS005G002082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (-28046009492918184521) (544481961637500000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (544481961637500000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2177927846550000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (108074480916456815479 : Int) * (1 : Int) * (2177927846550000000000 : Int) = (108074480916456815479 : Int) * 544481961637500000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G002082P08AtanReduced * ((q11EdgeS005G002082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (108074480916456815479) (2177927846550000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2177927846550000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2177927846550000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 2177927846550000000000 + (108074480916456815479 : Int) * 1) * (2177927846550000000000 : Int) = (2286002327466456815479 : Int) * 1 * 2177927846550000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G002082P08AtanReduced * ((q11EdgeS005G002082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2286002327466456815479) (2177927846550000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (544481961637500000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (2177927846550000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2286002327466456815479 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2286002327466456815479 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-28046009492918184521 : Int) * 2177927846550000000000 * (2286002327466456815479 : Int) = (-112184037971672738084 : Int) * 544481961637500000000 * (2286002327466456815479 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G002082P08AtanReduced - ((q11EdgeS005G002082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G002082P08AtanReduced * ((q11EdgeS005G002082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-112184037971672738084) (2286002327466456815479) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G002082P08AtanRatio = N3.frac (-112184037971672738084) (2286002327466456815479) := by simp only [q11EdgeS005G002082P08AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (2286002327466456815479 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (2286002327466456815479 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-112184037971672738084 : Int) * 2286002327466456815479 = (-112184037971672738084 : Int) * 2286002327466456815479 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G002082P08AtanReduced - ((q11EdgeS005G002082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G002082P08AtanReduced * ((q11EdgeS005G002082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G002082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G002082P08AtanDown_exact : rdn q11EdgeS005G002082P08AtanRatio = q11EdgeS005G002082P08AtanDown := by
  have hBridge1 : q11EdgeS005G002082P08AtanRatio = N3.frac (-112184037971672738084) (2286002327466456815479) := by simp only [q11EdgeS005G002082P08AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (2286002327466456815479 : Nat) := by decide +kernel
  have hInt3 : (-53957799045 : Int) * 2286002327466456815479 ≤ (-112184037971672738084 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-112184037971672738084 : Int) * 1099511627776 < ((-53957799045 : Int)+1) * 2286002327466456815479 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G002082P08AtanRatio) = N3.frac (-53957799045) 1099511627776 := root129_rdn_cert (-53957799045 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G002082P08AtanDown = N3.frac (-53957799045) (1099511627776) := by simp only [q11EdgeS005G002082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-53957799045 : Int) * 1099511627776 = (-53957799045 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G002082P08AtanRatio) = q11EdgeS005G002082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G002082P08AtanUp_exact : rup q11EdgeS005G002082P08AtanRatio = q11EdgeS005G002082P08AtanUp := by
  have hBridge1 : q11EdgeS005G002082P08AtanRatio = N3.frac (-112184037971672738084) (2286002327466456815479) := by simp only [q11EdgeS005G002082P08AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (2286002327466456815479 : Nat) := by decide +kernel
  have hInt3 : ((-53957799044 : Int)-1) * 2286002327466456815479 < (-112184037971672738084 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-112184037971672738084 : Int) * 1099511627776 ≤ (-53957799044 : Int) * 2286002327466456815479 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G002082P08AtanRatio) = N3.frac (-53957799044) 1099511627776 := root129_rup_cert (-53957799044 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G002082P08AtanUp = N3.frac (-13489449761) (274877906944) := by simp only [q11EdgeS005G002082P08AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-53957799044 : Int) * 274877906944 = (-13489449761 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G002082P08AtanRatio) = q11EdgeS005G002082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G002082P08AtanH0 : Rat := ((198673854816369510367785964557415700228441542852484931518231388372195653850354321688579867453558776135247599367402915836977 : Rat) / (77 * 2 ^ 400))
def q11EdgeS005G002082P08AtanH1 : Rat := ((164233753489042805658221901825647919318999564779565434191752067494210698076395055539008452253863797 : Rat) / (231 * 2 ^ 320))
def q11EdgeS005G002082P08AtanH2 : Rat := ((135813632072304427196782392850982873991645726021192678752342798855922823877 : Rat) / (385 * 2 ^ 240))
def q11EdgeS005G002082P08AtanH3 : Rat := ((16046464186887873221654668789088231100654472197911 : Rat) / (77 * 2 ^ 160))
def q11EdgeS005G002082P08AtanH4 : Rat := ((13271981019060895495559711 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G002082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G002082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G002082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G002082P08AtanP1 : Rat := ((2911444077780602912025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G002082P08AtanP2 : Rat := ((8476506618043745379017617558111909889600625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G002082P08AtanP3 : Rat := ((24678874993371549560481094769914912950875390072404769139260015625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G002082P08AtanP4 : Rat := ((71851164445739413913501420798042602542152324802295181520477899038937924075522000390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G002082P08AtanP5 : Rat := ((209190647207188232722646433518741758903941483841836274795230484464830826579803121117037672105000062509765625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G002082P08AtanP6 : Rat := ((609046870938459600362772110608926162622652829500292621593455062473407251607080431729495041631113931765477043922383201875244140625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G002082P08AtanH6_exact : hsum (-q11EdgeS005G002082P08AtanDown ^ 2) 6 0 = q11EdgeS005G002082P08AtanH6 := by
  have hBridge1 : q11EdgeS005G002082P08AtanDown = N3.frac (-53957799045) (1099511627776) := by simp only [q11EdgeS005G002082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-53957799045 : Int) * (-53957799045 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2911444077780602912025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G002082P08AtanDown * q11EdgeS005G002082P08AtanDown) = N3.frac (2911444077780602912025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P08AtanDown ^ 2) = (q11EdgeS005G002082P08AtanDown * q11EdgeS005G002082P08AtanDown) := pow_two q11EdgeS005G002082P08AtanDown
  have hBridge8 : (q11EdgeS005G002082P08AtanDown ^ 2) = N3.frac (2911444077780602912025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G002082P08AtanDown ^ 2)) = N3.frac (-2911444077780602912025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2911444077780602912025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G002082P08AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G002082P08AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G002082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G002082P08AtanH5_exact : hsum (-q11EdgeS005G002082P08AtanDown ^ 2) 5 1 = q11EdgeS005G002082P08AtanH5 := by
  have hBridge1 : q11EdgeS005G002082P08AtanDown = N3.frac (-53957799045) (1099511627776) := by simp only [q11EdgeS005G002082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-53957799045 : Int) * (-53957799045 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2911444077780602912025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G002082P08AtanDown * q11EdgeS005G002082P08AtanDown) = N3.frac (2911444077780602912025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P08AtanDown ^ 2) = (q11EdgeS005G002082P08AtanDown * q11EdgeS005G002082P08AtanDown) := pow_two q11EdgeS005G002082P08AtanDown
  have hBridge8 : (q11EdgeS005G002082P08AtanDown ^ 2) = N3.frac (2911444077780602912025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G002082P08AtanDown ^ 2)) = N3.frac (-2911444077780602912025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2911444077780602912025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G002082P08AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G002082P08AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G002082P08AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G002082P08AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-2911444077780602912025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G002082P08AtanDown ^ 2)) * q11EdgeS005G002082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G002082P08AtanDown ^ 2)) * q11EdgeS005G002082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G002082P08AtanDown ^ 2)) * q11EdgeS005G002082P08AtanH6)) = q11EdgeS005G002082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G002082P08AtanDown ^ 2) 5 0 q11EdgeS005G002082P08AtanH6 q11EdgeS005G002082P08AtanH5 q11EdgeS005G002082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_5e5c18e86ea8a0ad : q11EdgeS005G002082P08AtanH4 = N3.frac (13271981019060895495559711) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G002082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082P08AtanH4_exact : hsum (-q11EdgeS005G002082P08AtanDown ^ 2) 4 2 = q11EdgeS005G002082P08AtanH4 := by
  have hBridge1 : q11EdgeS005G002082P08AtanDown = N3.frac (-53957799045) (1099511627776) := by simp only [q11EdgeS005G002082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-53957799045 : Int) * (-53957799045 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2911444077780602912025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G002082P08AtanDown * q11EdgeS005G002082P08AtanDown) = N3.frac (2911444077780602912025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P08AtanDown ^ 2) = (q11EdgeS005G002082P08AtanDown * q11EdgeS005G002082P08AtanDown) := pow_two q11EdgeS005G002082P08AtanDown
  have hBridge8 : (q11EdgeS005G002082P08AtanDown ^ 2) = N3.frac (2911444077780602912025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G002082P08AtanDown ^ 2)) = N3.frac (-2911444077780602912025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2911444077780602912025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G002082P08AtanH4 = N3.frac (13271981019060895495559711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5e5c18e86ea8a0ad
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G002082P08AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G002082P08AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2911444077780602912025 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-2911444077780602912025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G002082P08AtanDown ^ 2)) * q11EdgeS005G002082P08AtanH5) = N3.frac (-2911444077780602912025) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-2911444077780602912025 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13271981019060895495559711 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G002082P08AtanDown ^ 2)) * q11EdgeS005G002082P08AtanH5)) = N3.frac (13271981019060895495559711) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13271981019060895495559711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13271981019060895495559711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G002082P08AtanDown ^ 2)) * q11EdgeS005G002082P08AtanH5)) = q11EdgeS005G002082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G002082P08AtanDown ^ 2) 4 1 q11EdgeS005G002082P08AtanH5 q11EdgeS005G002082P08AtanH4 q11EdgeS005G002082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_298599e3d62d5dcc : q11EdgeS005G002082P08AtanH3 = N3.frac (16046464186887873221654668789088231100654472197911) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G002082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082P08AtanH3_exact : hsum (-q11EdgeS005G002082P08AtanDown ^ 2) 3 3 = q11EdgeS005G002082P08AtanH3 := by
  have hBridge1 : q11EdgeS005G002082P08AtanDown = N3.frac (-53957799045) (1099511627776) := by simp only [q11EdgeS005G002082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-53957799045 : Int) * (-53957799045 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2911444077780602912025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G002082P08AtanDown * q11EdgeS005G002082P08AtanDown) = N3.frac (2911444077780602912025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P08AtanDown ^ 2) = (q11EdgeS005G002082P08AtanDown * q11EdgeS005G002082P08AtanDown) := pow_two q11EdgeS005G002082P08AtanDown
  have hBridge8 : (q11EdgeS005G002082P08AtanDown ^ 2) = N3.frac (2911444077780602912025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G002082P08AtanDown ^ 2)) = N3.frac (-2911444077780602912025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2911444077780602912025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G002082P08AtanH3 = N3.frac (16046464186887873221654668789088231100654472197911) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_298599e3d62d5dcc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G002082P08AtanH4 = N3.frac (13271981019060895495559711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5e5c18e86ea8a0ad
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2911444077780602912025 : Int) * (13271981019060895495559711 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-4293403393151268369409195827268873651540824975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G002082P08AtanDown ^ 2)) * q11EdgeS005G002082P08AtanH4) = N3.frac (-4293403393151268369409195827268873651540824975) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-4293403393151268369409195827268873651540824975 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16046464186887873221654668789088231100654472197911 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G002082P08AtanDown ^ 2)) * q11EdgeS005G002082P08AtanH4)) = N3.frac (16046464186887873221654668789088231100654472197911) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16046464186887873221654668789088231100654472197911 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16046464186887873221654668789088231100654472197911 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G002082P08AtanDown ^ 2)) * q11EdgeS005G002082P08AtanH4)) = q11EdgeS005G002082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G002082P08AtanDown ^ 2) 3 2 q11EdgeS005G002082P08AtanH4 q11EdgeS005G002082P08AtanH3 q11EdgeS005G002082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_dcb77aab41cacfb1 : q11EdgeS005G002082P08AtanH2 = N3.frac (135813632072304427196782392850982873991645726021192678752342798855922823877) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G002082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082P08AtanH2_exact : hsum (-q11EdgeS005G002082P08AtanDown ^ 2) 2 4 = q11EdgeS005G002082P08AtanH2 := by
  have hBridge1 : q11EdgeS005G002082P08AtanDown = N3.frac (-53957799045) (1099511627776) := by simp only [q11EdgeS005G002082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-53957799045 : Int) * (-53957799045 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2911444077780602912025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G002082P08AtanDown * q11EdgeS005G002082P08AtanDown) = N3.frac (2911444077780602912025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P08AtanDown ^ 2) = (q11EdgeS005G002082P08AtanDown * q11EdgeS005G002082P08AtanDown) := pow_two q11EdgeS005G002082P08AtanDown
  have hBridge8 : (q11EdgeS005G002082P08AtanDown ^ 2) = N3.frac (2911444077780602912025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G002082P08AtanDown ^ 2)) = N3.frac (-2911444077780602912025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2911444077780602912025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G002082P08AtanH2 = N3.frac (135813632072304427196782392850982873991645726021192678752342798855922823877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_dcb77aab41cacfb1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G002082P08AtanH3 = N3.frac (16046464186887873221654668789088231100654472197911) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_298599e3d62d5dcc
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-2911444077780602912025 : Int) * (16046464186887873221654668789088231100654472197911 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-46718383126233236226302941244370345414106807645996204604175728721779775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G002082P08AtanDown ^ 2)) * q11EdgeS005G002082P08AtanH3) = N3.frac (-46718383126233236226302941244370345414106807645996204604175728721779775) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-46718383126233236226302941244370345414106807645996204604175728721779775 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135813632072304427196782392850982873991645726021192678752342798855922823877 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G002082P08AtanDown ^ 2)) * q11EdgeS005G002082P08AtanH3)) = N3.frac (135813632072304427196782392850982873991645726021192678752342798855922823877) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135813632072304427196782392850982873991645726021192678752342798855922823877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135813632072304427196782392850982873991645726021192678752342798855922823877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G002082P08AtanDown ^ 2)) * q11EdgeS005G002082P08AtanH3)) = q11EdgeS005G002082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G002082P08AtanDown ^ 2) 2 3 q11EdgeS005G002082P08AtanH3 q11EdgeS005G002082P08AtanH2 q11EdgeS005G002082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_2c845e59bc5a2a6b : q11EdgeS005G002082P08AtanH1 = N3.frac (164233753489042805658221901825647919318999564779565434191752067494210698076395055539008452253863797) (((231 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G002082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082P08AtanH1_exact : hsum (-q11EdgeS005G002082P08AtanDown ^ 2) 1 5 = q11EdgeS005G002082P08AtanH1 := by
  have hBridge1 : q11EdgeS005G002082P08AtanDown = N3.frac (-53957799045) (1099511627776) := by simp only [q11EdgeS005G002082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-53957799045 : Int) * (-53957799045 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2911444077780602912025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G002082P08AtanDown * q11EdgeS005G002082P08AtanDown) = N3.frac (2911444077780602912025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P08AtanDown ^ 2) = (q11EdgeS005G002082P08AtanDown * q11EdgeS005G002082P08AtanDown) := pow_two q11EdgeS005G002082P08AtanDown
  have hBridge8 : (q11EdgeS005G002082P08AtanDown ^ 2) = N3.frac (2911444077780602912025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G002082P08AtanDown ^ 2)) = N3.frac (-2911444077780602912025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2911444077780602912025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G002082P08AtanH1 = N3.frac (164233753489042805658221901825647919318999564779565434191752067494210698076395055539008452253863797) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2c845e59bc5a2a6b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G002082P08AtanH2 = N3.frac (135813632072304427196782392850982873991645726021192678752342798855922823877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_dcb77aab41cacfb1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-2911444077780602912025 : Int) * (135813632072304427196782392850982873991645726021192678752342798855922823877 : Int) * (((77 * 2 ^ 320 : Nat) : Int) : Int) = (-79082758955756895398256516469197835136227813965609698056712102700073602904755604253209480084185 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G002082P08AtanDown ^ 2)) * q11EdgeS005G002082P08AtanH2) = N3.frac (-79082758955756895398256516469197835136227813965609698056712102700073602904755604253209480084185) (((77 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 320 : Nat) : Int) + (-79082758955756895398256516469197835136227813965609698056712102700073602904755604253209480084185 : Int) * 3) * (((231 * 2 ^ 320 : Nat) : Int) : Int) = (164233753489042805658221901825647919318999564779565434191752067494210698076395055539008452253863797 : Int) * 3 * ((77 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G002082P08AtanDown ^ 2)) * q11EdgeS005G002082P08AtanH2)) = N3.frac (164233753489042805658221901825647919318999564779565434191752067494210698076395055539008452253863797) (((231 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (164233753489042805658221901825647919318999564779565434191752067494210698076395055539008452253863797 : Int) * ((231 * 2 ^ 320 : Nat) : Int) = (164233753489042805658221901825647919318999564779565434191752067494210698076395055539008452253863797 : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G002082P08AtanDown ^ 2)) * q11EdgeS005G002082P08AtanH2)) = q11EdgeS005G002082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G002082P08AtanDown ^ 2) 1 4 q11EdgeS005G002082P08AtanH2 q11EdgeS005G002082P08AtanH1 q11EdgeS005G002082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_1c9bd46d552530fa : q11EdgeS005G002082P08AtanH0 = N3.frac (198673854816369510367785964557415700228441542852484931518231388372195653850354321688579867453558776135247599367402915836977) (((77 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G002082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082P08AtanH0_exact : hsum (-q11EdgeS005G002082P08AtanDown ^ 2) 0 6 = q11EdgeS005G002082P08AtanH0 := by
  have hBridge1 : q11EdgeS005G002082P08AtanDown = N3.frac (-53957799045) (1099511627776) := by simp only [q11EdgeS005G002082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-53957799045 : Int) * (-53957799045 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2911444077780602912025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G002082P08AtanDown * q11EdgeS005G002082P08AtanDown) = N3.frac (2911444077780602912025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P08AtanDown ^ 2) = (q11EdgeS005G002082P08AtanDown * q11EdgeS005G002082P08AtanDown) := pow_two q11EdgeS005G002082P08AtanDown
  have hBridge8 : (q11EdgeS005G002082P08AtanDown ^ 2) = N3.frac (2911444077780602912025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G002082P08AtanDown ^ 2)) = N3.frac (-2911444077780602912025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2911444077780602912025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G002082P08AtanH0 = N3.frac (198673854816369510367785964557415700228441542852484931518231388372195653850354321688579867453558776135247599367402915836977) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1c9bd46d552530fa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G002082P08AtanH1 = N3.frac (164233753489042805658221901825647919318999564779565434191752067494210698076395055539008452253863797) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2c845e59bc5a2a6b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-2911444077780602912025 : Int) * (164233753489042805658221901825647919318999564779565434191752067494210698076395055539008452253863797 : Int) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (-159385796322451035719811686816214094945803195365278969729382081434213044942450297902824749011836885316944874498641152975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G002082P08AtanDown ^ 2)) * q11EdgeS005G002082P08AtanH1) = N3.frac (-159385796322451035719811686816214094945803195365278969729382081434213044942450297902824749011836885316944874498641152975) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 400 : Nat) : Int) + (-159385796322451035719811686816214094945803195365278969729382081434213044942450297902824749011836885316944874498641152975 : Int) * 1) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (198673854816369510367785964557415700228441542852484931518231388372195653850354321688579867453558776135247599367402915836977 : Int) * 1 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G002082P08AtanDown ^ 2)) * q11EdgeS005G002082P08AtanH1)) = N3.frac (198673854816369510367785964557415700228441542852484931518231388372195653850354321688579867453558776135247599367402915836977) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (198673854816369510367785964557415700228441542852484931518231388372195653850354321688579867453558776135247599367402915836977 : Int) * ((77 * 2 ^ 400 : Nat) : Int) = (198673854816369510367785964557415700228441542852484931518231388372195653850354321688579867453558776135247599367402915836977 : Int) * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G002082P08AtanDown ^ 2)) * q11EdgeS005G002082P08AtanH1)) = q11EdgeS005G002082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G002082P08AtanDown ^ 2) 0 5 q11EdgeS005G002082P08AtanH1 q11EdgeS005G002082P08AtanH0 q11EdgeS005G002082P08AtanH1_exact hBridge33
theorem q11EdgeS005G002082P08AtanP0_exact : (q11EdgeS005G002082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G002082P08AtanP0 := by
  have hBridge1 : q11EdgeS005G002082P08AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G002082P08AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G002082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b7b3f568c5c78555 : q11EdgeS005G002082P08AtanP1 = N3.frac (2911444077780602912025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G002082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082P08AtanP1_exact : (q11EdgeS005G002082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G002082P08AtanP1 := by
  have hBridge1 : q11EdgeS005G002082P08AtanP1 = N3.frac (2911444077780602912025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b7b3f568c5c78555
  have hBridge2 : q11EdgeS005G002082P08AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G002082P08AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G002082P08AtanDown = N3.frac (-53957799045) (1099511627776) := by simp only [q11EdgeS005G002082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-53957799045 : Int) * (-53957799045 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2911444077780602912025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G002082P08AtanDown * q11EdgeS005G002082P08AtanDown) = N3.frac (2911444077780602912025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082P08AtanDown ^ 2) = (q11EdgeS005G002082P08AtanDown * q11EdgeS005G002082P08AtanDown) := pow_two q11EdgeS005G002082P08AtanDown
  have hBridge10 : (q11EdgeS005G002082P08AtanDown ^ 2) = N3.frac (2911444077780602912025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2911444077780602912025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2911444077780602912025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G002082P08AtanP0 * (q11EdgeS005G002082P08AtanDown ^ 2)) = N3.frac (2911444077780602912025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2911444077780602912025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2911444077780602912025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G002082P08AtanP0 * (q11EdgeS005G002082P08AtanDown ^ 2)) = q11EdgeS005G002082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082P08AtanDown ^ 2) 0 q11EdgeS005G002082P08AtanP0 q11EdgeS005G002082P08AtanP1 q11EdgeS005G002082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e1523cafa6630541 : q11EdgeS005G002082P08AtanP2 = N3.frac (8476506618043745379017617558111909889600625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G002082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082P08AtanP2_exact : (q11EdgeS005G002082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G002082P08AtanP2 := by
  have hBridge1 : q11EdgeS005G002082P08AtanP2 = N3.frac (8476506618043745379017617558111909889600625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e1523cafa6630541
  have hBridge2 : q11EdgeS005G002082P08AtanP1 = N3.frac (2911444077780602912025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b7b3f568c5c78555
  have hBridge3 : q11EdgeS005G002082P08AtanDown = N3.frac (-53957799045) (1099511627776) := by simp only [q11EdgeS005G002082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-53957799045 : Int) * (-53957799045 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2911444077780602912025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G002082P08AtanDown * q11EdgeS005G002082P08AtanDown) = N3.frac (2911444077780602912025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082P08AtanDown ^ 2) = (q11EdgeS005G002082P08AtanDown * q11EdgeS005G002082P08AtanDown) := pow_two q11EdgeS005G002082P08AtanDown
  have hBridge10 : (q11EdgeS005G002082P08AtanDown ^ 2) = N3.frac (2911444077780602912025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2911444077780602912025 : Int) * (2911444077780602912025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (8476506618043745379017617558111909889600625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G002082P08AtanP1 * (q11EdgeS005G002082P08AtanDown ^ 2)) = N3.frac (8476506618043745379017617558111909889600625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8476506618043745379017617558111909889600625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (8476506618043745379017617558111909889600625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G002082P08AtanP1 * (q11EdgeS005G002082P08AtanDown ^ 2)) = q11EdgeS005G002082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082P08AtanDown ^ 2) 1 q11EdgeS005G002082P08AtanP1 q11EdgeS005G002082P08AtanP2 q11EdgeS005G002082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_c43ffff4764c3ab5 : q11EdgeS005G002082P08AtanP3 = N3.frac (24678874993371549560481094769914912950875390072404769139260015625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G002082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082P08AtanP3_exact : (q11EdgeS005G002082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G002082P08AtanP3 := by
  have hBridge1 : q11EdgeS005G002082P08AtanP3 = N3.frac (24678874993371549560481094769914912950875390072404769139260015625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c43ffff4764c3ab5
  have hBridge2 : q11EdgeS005G002082P08AtanP2 = N3.frac (8476506618043745379017617558111909889600625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e1523cafa6630541
  have hBridge3 : q11EdgeS005G002082P08AtanDown = N3.frac (-53957799045) (1099511627776) := by simp only [q11EdgeS005G002082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-53957799045 : Int) * (-53957799045 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2911444077780602912025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G002082P08AtanDown * q11EdgeS005G002082P08AtanDown) = N3.frac (2911444077780602912025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082P08AtanDown ^ 2) = (q11EdgeS005G002082P08AtanDown * q11EdgeS005G002082P08AtanDown) := pow_two q11EdgeS005G002082P08AtanDown
  have hBridge10 : (q11EdgeS005G002082P08AtanDown ^ 2) = N3.frac (2911444077780602912025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8476506618043745379017617558111909889600625 : Int) * (2911444077780602912025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (24678874993371549560481094769914912950875390072404769139260015625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G002082P08AtanP2 * (q11EdgeS005G002082P08AtanDown ^ 2)) = N3.frac (24678874993371549560481094769914912950875390072404769139260015625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (24678874993371549560481094769914912950875390072404769139260015625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (24678874993371549560481094769914912950875390072404769139260015625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G002082P08AtanP2 * (q11EdgeS005G002082P08AtanDown ^ 2)) = q11EdgeS005G002082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082P08AtanDown ^ 2) 2 q11EdgeS005G002082P08AtanP2 q11EdgeS005G002082P08AtanP3 q11EdgeS005G002082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_dc502ab003296772 : q11EdgeS005G002082P08AtanP4 = N3.frac (71851164445739413913501420798042602542152324802295181520477899038937924075522000390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G002082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082P08AtanP4_exact : (q11EdgeS005G002082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G002082P08AtanP4 := by
  have hBridge1 : q11EdgeS005G002082P08AtanP4 = N3.frac (71851164445739413913501420798042602542152324802295181520477899038937924075522000390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_dc502ab003296772
  have hBridge2 : q11EdgeS005G002082P08AtanP3 = N3.frac (24678874993371549560481094769914912950875390072404769139260015625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c43ffff4764c3ab5
  have hBridge3 : q11EdgeS005G002082P08AtanDown = N3.frac (-53957799045) (1099511627776) := by simp only [q11EdgeS005G002082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-53957799045 : Int) * (-53957799045 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2911444077780602912025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G002082P08AtanDown * q11EdgeS005G002082P08AtanDown) = N3.frac (2911444077780602912025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082P08AtanDown ^ 2) = (q11EdgeS005G002082P08AtanDown * q11EdgeS005G002082P08AtanDown) := pow_two q11EdgeS005G002082P08AtanDown
  have hBridge10 : (q11EdgeS005G002082P08AtanDown ^ 2) = N3.frac (2911444077780602912025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (24678874993371549560481094769914912950875390072404769139260015625 : Int) * (2911444077780602912025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (71851164445739413913501420798042602542152324802295181520477899038937924075522000390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G002082P08AtanP3 * (q11EdgeS005G002082P08AtanDown ^ 2)) = N3.frac (71851164445739413913501420798042602542152324802295181520477899038937924075522000390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (71851164445739413913501420798042602542152324802295181520477899038937924075522000390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (71851164445739413913501420798042602542152324802295181520477899038937924075522000390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G002082P08AtanP3 * (q11EdgeS005G002082P08AtanDown ^ 2)) = q11EdgeS005G002082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082P08AtanDown ^ 2) 3 q11EdgeS005G002082P08AtanP3 q11EdgeS005G002082P08AtanP4 q11EdgeS005G002082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_dabd7bc42246bd17 : q11EdgeS005G002082P08AtanP5 = N3.frac (209190647207188232722646433518741758903941483841836274795230484464830826579803121117037672105000062509765625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G002082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082P08AtanP5_exact : (q11EdgeS005G002082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G002082P08AtanP5 := by
  have hBridge1 : q11EdgeS005G002082P08AtanP5 = N3.frac (209190647207188232722646433518741758903941483841836274795230484464830826579803121117037672105000062509765625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_dabd7bc42246bd17
  have hBridge2 : q11EdgeS005G002082P08AtanP4 = N3.frac (71851164445739413913501420798042602542152324802295181520477899038937924075522000390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_dc502ab003296772
  have hBridge3 : q11EdgeS005G002082P08AtanDown = N3.frac (-53957799045) (1099511627776) := by simp only [q11EdgeS005G002082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-53957799045 : Int) * (-53957799045 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2911444077780602912025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G002082P08AtanDown * q11EdgeS005G002082P08AtanDown) = N3.frac (2911444077780602912025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082P08AtanDown ^ 2) = (q11EdgeS005G002082P08AtanDown * q11EdgeS005G002082P08AtanDown) := pow_two q11EdgeS005G002082P08AtanDown
  have hBridge10 : (q11EdgeS005G002082P08AtanDown ^ 2) = N3.frac (2911444077780602912025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (71851164445739413913501420798042602542152324802295181520477899038937924075522000390625 : Int) * (2911444077780602912025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (209190647207188232722646433518741758903941483841836274795230484464830826579803121117037672105000062509765625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G002082P08AtanP4 * (q11EdgeS005G002082P08AtanDown ^ 2)) = N3.frac (209190647207188232722646433518741758903941483841836274795230484464830826579803121117037672105000062509765625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (209190647207188232722646433518741758903941483841836274795230484464830826579803121117037672105000062509765625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (209190647207188232722646433518741758903941483841836274795230484464830826579803121117037672105000062509765625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G002082P08AtanP4 * (q11EdgeS005G002082P08AtanDown ^ 2)) = q11EdgeS005G002082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082P08AtanDown ^ 2) 4 q11EdgeS005G002082P08AtanP4 q11EdgeS005G002082P08AtanP5 q11EdgeS005G002082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_71510bd5cd65190a : q11EdgeS005G002082P08AtanP6 = N3.frac (609046870938459600362772110608926162622652829500292621593455062473407251607080431729495041631113931765477043922383201875244140625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G002082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082P08AtanP6_exact : (q11EdgeS005G002082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G002082P08AtanP6 := by
  have hBridge1 : q11EdgeS005G002082P08AtanP6 = N3.frac (609046870938459600362772110608926162622652829500292621593455062473407251607080431729495041631113931765477043922383201875244140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_71510bd5cd65190a
  have hBridge2 : q11EdgeS005G002082P08AtanP5 = N3.frac (209190647207188232722646433518741758903941483841836274795230484464830826579803121117037672105000062509765625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_dabd7bc42246bd17
  have hBridge3 : q11EdgeS005G002082P08AtanDown = N3.frac (-53957799045) (1099511627776) := by simp only [q11EdgeS005G002082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-53957799045 : Int) * (-53957799045 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2911444077780602912025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G002082P08AtanDown * q11EdgeS005G002082P08AtanDown) = N3.frac (2911444077780602912025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082P08AtanDown ^ 2) = (q11EdgeS005G002082P08AtanDown * q11EdgeS005G002082P08AtanDown) := pow_two q11EdgeS005G002082P08AtanDown
  have hBridge10 : (q11EdgeS005G002082P08AtanDown ^ 2) = N3.frac (2911444077780602912025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (209190647207188232722646433518741758903941483841836274795230484464830826579803121117037672105000062509765625 : Int) * (2911444077780602912025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (609046870938459600362772110608926162622652829500292621593455062473407251607080431729495041631113931765477043922383201875244140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G002082P08AtanP5 * (q11EdgeS005G002082P08AtanDown ^ 2)) = N3.frac (609046870938459600362772110608926162622652829500292621593455062473407251607080431729495041631113931765477043922383201875244140625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (609046870938459600362772110608926162622652829500292621593455062473407251607080431729495041631113931765477043922383201875244140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (609046870938459600362772110608926162622652829500292621593455062473407251607080431729495041631113931765477043922383201875244140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G002082P08AtanP5 * (q11EdgeS005G002082P08AtanDown ^ 2)) = q11EdgeS005G002082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082P08AtanDown ^ 2) 5 q11EdgeS005G002082P08AtanP5 q11EdgeS005G002082P08AtanP6 q11EdgeS005G002082P08AtanP5_exact hBridge19
def q11EdgeS005G002082P08AtanSeries : QI := ⟨((-168475964043305405526249642248288491688961945284615010305587026387091886111460242442374756505963506411332061047487226758273958324172987488188673455007943486545 : Rat) / (1001 * 2 ^ 520)), ((-168475964040180530166507718677823646415217122734050291795221293262556565120950349312399683766490797902727476213400839346197759997867570887247768857165858739119 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS005G002082P08AtanShifted : QI := ⟨((321020783014780600770720921195586827399728525102804116049786452984698101389737875181954463709847627313060606022213338351958966841112237669326368836510345994792034803010521211 : Rat) / (477313995361328125 * 2 ^ 520)), ((321020783016270657460275891950332113196104612887783551551291559843895131316664369328597053978008333936509582078497529207752191144361734577436064131763051143432851778756392837 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS005G002082P08AtanPositive : QI := ⟨((321020783014780600770720921195586827399728525102804116049786452984698101389737875181954463709847627313060606022213338351958966841112237669326368836510345994792034803010521211 : Rat) / (477313995361328125 * 2 ^ 520)), ((321020783016270657460275891950332113196104612887783551551291559843895131316664369328597053978008333936509582078497529207752191144361734577436064131763051143432851778756392837 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS005G002082P08AtanValue : QI := ⟨((107721171241 : Rat) / 549755813888), ((53860585621 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_f0f437455e5254c8 : q11EdgeS005G002082P08AtanSeries.lo = N3.frac (-168475964043305405526249642248288491688961945284615010305587026387091886111460242442374756505963506411332061047487226758273958324172987488188673455007943486545) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G002082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9d7993d031a9d8b3 : q11EdgeS005G002082P08AtanSeries.hi = N3.frac (-168475964040180530166507718677823646415217122734050291795221293262556565120950349312399683766490797902727476213400839346197759997867570887247768857165858739119) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G002082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082P08AtanSeries_exact : atser q11EdgeS005G002082P08AtanRatio = q11EdgeS005G002082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G002082P08AtanRatio q11EdgeS005G002082P08AtanDown q11EdgeS005G002082P08AtanUp q11EdgeS005G002082P08AtanH0 q11EdgeS005G002082P08AtanP6 q11EdgeS005G002082P08AtanSeries
    q11EdgeS005G002082P08AtanDown_exact q11EdgeS005G002082P08AtanUp_exact q11EdgeS005G002082P08AtanH0_exact q11EdgeS005G002082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G002082P08AtanDown = N3.frac (-53957799045) (1099511627776) := by simp only [q11EdgeS005G002082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G002082P08AtanUp = N3.frac (-13489449761) (274877906944) := by simp only [q11EdgeS005G002082P08AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G002082P08AtanH0 = N3.frac (198673854816369510367785964557415700228441542852484931518231388372195653850354321688579867453558776135247599367402915836977) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1c9bd46d552530fa
  have hBridge7 : q11EdgeS005G002082P08AtanP6 = N3.frac (609046870938459600362772110608926162622652829500292621593455062473407251607080431729495041631113931765477043922383201875244140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_71510bd5cd65190a
  have hInt8 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-53957799045 : Int) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : q11EdgeS005G002082P08AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (-53957799045 : Int) * (198673854816369510367785964557415700228441542852484931518231388372195653850354321688579867453558776135247599367402915836977 : Int) * (((77 * 2 ^ 440 : Nat) : Int) : Int) = (-10720003933677171416890039117160528717454209362764138013751316007598282755879798991719677559491860312801831707984995656278652946286965 : Int) * 1099511627776 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G002082P08AtanDown * q11EdgeS005G002082P08AtanH0) = N3.frac (-10720003933677171416890039117160528717454209362764138013751316007598282755879798991719677559491860312801831707984995656278652946286965) (((77 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G002082P08AtanDown) = N3.frac (53957799045) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-53957799045) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (53957799045 : Int) * (609046870938459600362772110608926162622652829500292621593455062473407251607080431729495041631113931765477043922383201875244140625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (32862828671083453678225466643366950466036091538977437044635875948178029138660599234411935255655554549701452404524591384268090500157470703125 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G002082P08AtanDown) * q11EdgeS005G002082P08AtanP6) = N3.frac (32862828671083453678225466643366950466036091538977437044635875948178029138660599234411935255655554549701452404524591384268090500157470703125) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (32862828671083453678225466643366950466036091538977437044635875948178029138660599234411935255655554549701452404524591384268090500157470703125 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (32862828671083453678225466643366950466036091538977437044635875948178029138660599234411935255655554549701452404524591384268090500157470703125 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G002082P08AtanDown) * q11EdgeS005G002082P08AtanP6) / (13 : Rat)) = N3.frac (32862828671083453678225466643366950466036091538977437044635875948178029138660599234411935255655554549701452404524591384268090500157470703125) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt33 : ((-10720003933677171416890039117160528717454209362764138013751316007598282755879798991719677559491860312801831707984995656278652946286965 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (32862828671083453678225466643366950466036091538977437044635875948178029138660599234411935255655554549701452404524591384268090500157470703125 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (-168475964043305405526249642248288491688961945284615010305587026387091886111460242442374756505963506411332061047487226758273958324172987488188673455007943486545 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G002082P08AtanDown * q11EdgeS005G002082P08AtanH0) - (((-q11EdgeS005G002082P08AtanDown) * q11EdgeS005G002082P08AtanP6) / (13 : Rat))) = N3.frac (-168475964043305405526249642248288491688961945284615010305587026387091886111460242442374756505963506411332061047487226758273958324172987488188673455007943486545) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt38 : ((-10720003933677171416890039117160528717454209362764138013751316007598282755879798991719677559491860312801831707984995656278652946286965 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (32862828671083453678225466643366950466036091538977437044635875948178029138660599234411935255655554549701452404524591384268090500157470703125 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (-168475964043305400465374026901436625242240082206104638536028929384566581237535346422958269152231224311894031676531826104250288027385914310902736430757455205295 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G002082P08AtanDown * q11EdgeS005G002082P08AtanH0) + (((-q11EdgeS005G002082P08AtanDown) * q11EdgeS005G002082P08AtanP6) / (13 : Rat))) = N3.frac (-168475964043305400465374026901436625242240082206104638536028929384566581237535346422958269152231224311894031676531826104250288027385914310902736430757455205295) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-13489449761 : Int) * 1099511627776 - (-53957799045 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge44 : (q11EdgeS005G002082P08AtanUp - q11EdgeS005G002082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt48 : ((-168475964043305400465374026901436625242240082206104638536028929384566581237535346422958269152231224311894031676531826104250288027385914310902736430757455205295 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 520 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (-168475964040180530166507718677823646415217122734050291795221293262556565120950349312399683766490797902727476213400839346197759997867570887247768857165858739119 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G002082P08AtanDown * q11EdgeS005G002082P08AtanH0) + (((-q11EdgeS005G002082P08AtanDown) * q11EdgeS005G002082P08AtanP6) / (13 : Rat))) + (q11EdgeS005G002082P08AtanUp - q11EdgeS005G002082P08AtanDown)) = N3.frac (-168475964040180530166507718677823646415217122734050291795221293262556565120950349312399683766490797902727476213400839346197759997867570887247768857165858739119) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G002082P08AtanSeries.lo = N3.frac (-168475964043305405526249642248288491688961945284615010305587026387091886111460242442374756505963506411332061047487226758273958324172987488188673455007943486545) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f0f437455e5254c8
  have hBridge53 : q11EdgeS005G002082P08AtanSeries.hi = N3.frac (-168475964040180530166507718677823646415217122734050291795221293262556565120950349312399683766490797902727476213400839346197759997867570887247768857165858739119) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9d7993d031a9d8b3
  have hInt54 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt56 : (-168475964043305405526249642248288491688961945284615010305587026387091886111460242442374756505963506411332061047487226758273958324172987488188673455007943486545 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (-168475964043305405526249642248288491688961945284615010305587026387091886111460242442374756505963506411332061047487226758273958324172987488188673455007943486545 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G002082P08AtanDown * q11EdgeS005G002082P08AtanH0) - (((-q11EdgeS005G002082P08AtanDown) * q11EdgeS005G002082P08AtanP6) / (13 : Rat))) = q11EdgeS005G002082P08AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt60 : (-168475964040180530166507718677823646415217122734050291795221293262556565120950349312399683766490797902727476213400839346197759997867570887247768857165858739119 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (-168475964040180530166507718677823646415217122734050291795221293262556565120950349312399683766490797902727476213400839346197759997867570887247768857165858739119 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G002082P08AtanDown * q11EdgeS005G002082P08AtanH0) + (((-q11EdgeS005G002082P08AtanDown) * q11EdgeS005G002082P08AtanP6) / (13 : Rat))) + (q11EdgeS005G002082P08AtanUp - q11EdgeS005G002082P08AtanDown)) = q11EdgeS005G002082P08AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_e077788281c6e1a5 : q11EdgeS005G002082P08AtanShifted.lo = N3.frac (321020783014780600770720921195586827399728525102804116049786452984698101389737875181954463709847627313060606022213338351958966841112237669326368836510345994792034803010521211) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G002082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1f36436b838dfaf0 : q11EdgeS005G002082P08AtanShifted.hi = N3.frac (321020783016270657460275891950332113196104612887783551551291559843895131316664369328597053978008333936509582078497529207752191144361734577436064131763051143432851778756392837) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G002082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082P08AtanShifted_exact : atanS q11EdgeS005G002082P08AtanReduced = q11EdgeS005G002082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G002082P08AtanReduced q11EdgeS005G002082P08AtanRatio q11EdgeS005G002082P08AtanIndex q11EdgeS005G002082P08AtanSeries q11EdgeS005G002082P08AtanShifted
    q11EdgeS005G002082P08AtanIndex_exact q11EdgeS005G002082P08AtanRatio_exact q11EdgeS005G002082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G002082P08AtanSeries.lo = N3.frac (-168475964043305405526249642248288491688961945284615010305587026387091886111460242442374756505963506411332061047487226758273958324172987488188673455007943486545) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f0f437455e5254c8
  have hBridge9 : q11EdgeS005G002082P08AtanSeries.hi = N3.frac (-168475964040180530166507718677823646415217122734050291795221293262556565120950349312399683766490797902727476213400839346197759997867570887247768857165858739119) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9d7993d031a9d8b3
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (-168475964043305405526249642248288491688961945284615010305587026387091886111460242442374756505963506411332061047487226758273958324172987488188673455007943486545 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (321020783014780600770720921195586827399728525102804116049786452984698101389737875181954463709847627313060606022213338351958966841112237669326368836510345994792034803010521211 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G002082P08AtanSeries.lo) = N3.frac (321020783014780600770720921195586827399728525102804116049786452984698101389737875181954463709847627313060606022213338351958966841112237669326368836510345994792034803010521211) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (-168475964040180530166507718677823646415217122734050291795221293262556565120950349312399683766490797902727476213400839346197759997867570887247768857165858739119 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (321020783016270657460275891950332113196104612887783551551291559843895131316664369328597053978008333936509582078497529207752191144361734577436064131763051143432851778756392837 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G002082P08AtanSeries.hi) = N3.frac (321020783016270657460275891950332113196104612887783551551291559843895131316664369328597053978008333936509582078497529207752191144361734577436064131763051143432851778756392837) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G002082P08AtanShifted.lo = N3.frac (321020783014780600770720921195586827399728525102804116049786452984698101389737875181954463709847627313060606022213338351958966841112237669326368836510345994792034803010521211) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e077788281c6e1a5
  have hBridge21 : q11EdgeS005G002082P08AtanShifted.hi = N3.frac (321020783016270657460275891950332113196104612887783551551291559843895131316664369328597053978008333936509582078497529207752191144361734577436064131763051143432851778756392837) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1f36436b838dfaf0
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (321020783014780600770720921195586827399728525102804116049786452984698101389737875181954463709847627313060606022213338351958966841112237669326368836510345994792034803010521211 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (321020783014780600770720921195586827399728525102804116049786452984698101389737875181954463709847627313060606022213338351958966841112237669326368836510345994792034803010521211 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G002082P08AtanSeries.lo) = q11EdgeS005G002082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (321020783016270657460275891950332113196104612887783551551291559843895131316664369328597053978008333936509582078497529207752191144361734577436064131763051143432851778756392837 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (321020783016270657460275891950332113196104612887783551551291559843895131316664369328597053978008333936509582078497529207752191144361734577436064131763051143432851778756392837 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G002082P08AtanSeries.hi) = q11EdgeS005G002082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G002082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_c28d1e67dc5b43fc : q11EdgeS005G002082P08AtanPositive.lo = N3.frac (321020783014780600770720921195586827399728525102804116049786452984698101389737875181954463709847627313060606022213338351958966841112237669326368836510345994792034803010521211) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G002082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6efb301209bfbabd : q11EdgeS005G002082P08AtanPositive.hi = N3.frac (321020783016270657460275891950332113196104612887783551551291559843895131316664369328597053978008333936509582078497529207752191144361734577436064131763051143432851778756392837) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G002082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082P08AtanPositive_exact : atanP q11EdgeS005G002082P08AtanMagnitude = q11EdgeS005G002082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G002082P08AtanMagnitude q11EdgeS005G002082P08AtanReduced q11EdgeS005G002082P08AtanShifted q11EdgeS005G002082P08AtanPositive
    q11EdgeS005G002082P08AtanReduced_exact q11EdgeS005G002082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G002082P08AtanMagnitude = N3.frac (108074480916456815479) (544481961637500000000) := by simp only [q11EdgeS005G002082P08AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (544481961637500000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (108074480916456815479 : Int) * 1 ≤ (1 : Int) * 544481961637500000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G002082P08AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G002082P08AtanShifted.lo = N3.frac (321020783014780600770720921195586827399728525102804116049786452984698101389737875181954463709847627313060606022213338351958966841112237669326368836510345994792034803010521211) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e077788281c6e1a5
  have hBridge10 : q11EdgeS005G002082P08AtanShifted.hi = N3.frac (321020783016270657460275891950332113196104612887783551551291559843895131316664369328597053978008333936509582078497529207752191144361734577436064131763051143432851778756392837) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1f36436b838dfaf0
  have hBridge11 : q11EdgeS005G002082P08AtanPositive.lo = N3.frac (321020783014780600770720921195586827399728525102804116049786452984698101389737875181954463709847627313060606022213338351958966841112237669326368836510345994792034803010521211) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c28d1e67dc5b43fc
  have hBridge12 : q11EdgeS005G002082P08AtanPositive.hi = N3.frac (321020783016270657460275891950332113196104612887783551551291559843895131316664369328597053978008333936509582078497529207752191144361734577436064131763051143432851778756392837) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6efb301209bfbabd
  have hInt13 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt14 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt15 : (321020783014780600770720921195586827399728525102804116049786452984698101389737875181954463709847627313060606022213338351958966841112237669326368836510345994792034803010521211 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (321020783014780600770720921195586827399728525102804116049786452984698101389737875181954463709847627313060606022213338351958966841112237669326368836510345994792034803010521211 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G002082P08AtanShifted.lo = q11EdgeS005G002082P08AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt19 : (321020783016270657460275891950332113196104612887783551551291559843895131316664369328597053978008333936509582078497529207752191144361734577436064131763051143432851778756392837 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (321020783016270657460275891950332113196104612887783551551291559843895131316664369328597053978008333936509582078497529207752191144361734577436064131763051143432851778756392837 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G002082P08AtanShifted.hi = q11EdgeS005G002082P08AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G002082P08AtanValue_exact : atanI q11EdgeS005G002082P08AtanArgument = q11EdgeS005G002082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G002082P08AtanArgument q11EdgeS005G002082P08AtanMagnitude q11EdgeS005G002082P08AtanPositive q11EdgeS005G002082P08AtanValue
    q11EdgeS005G002082P08AtanMagnitude_exact q11EdgeS005G002082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G002082P08AtanArgument = N3.frac (108074480916456815479) (544481961637500000000) := by simp only [q11EdgeS005G002082P08AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (544481961637500000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 544481961637500000000 ≤ (108074480916456815479 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G002082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G002082P08AtanPositive.lo = N3.frac (321020783014780600770720921195586827399728525102804116049786452984698101389737875181954463709847627313060606022213338351958966841112237669326368836510345994792034803010521211) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c28d1e67dc5b43fc
  have hBridge10 : q11EdgeS005G002082P08AtanPositive.hi = N3.frac (321020783016270657460275891950332113196104612887783551551291559843895131316664369328597053978008333936509582078497529207752191144361734577436064131763051143432851778756392837) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6efb301209bfbabd
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (215442342482 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (321020783014780600770720921195586827399728525102804116049786452984698101389737875181954463709847627313060606022213338351958966841112237669326368836510345994792034803010521211 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 434264512878869193934627248252910161906437142937877362046929453579445685954618002849590173617620456957349393906743036297225050457567865179799150834800588857341681960784756736 rfl
  have hInt13 : (321020783014780600770720921195586827399728525102804116049786452984698101389737875181954463709847627313060606022213338351958966841112237669326368836510345994792034803010521211 : Int) * 1099511627776 < ((215442342482 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1204067486373149812006974195009303213777992201106676565089457876152669279145921611869486507591494573696669391499100779242888186443647774043391777223682099142658318039215243263 rfl
  have hBridge14 : (rdn q11EdgeS005G002082P08AtanPositive.lo) = N3.frac (215442342482) 1099511627776 := root129_rdn_cert (215442342482 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((215442342484 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (321020783016270657460275891950332113196104612887783551551291559843895131316664369328597053978008333936509582078497529207752191144361734577436064131763051143432851778756392837 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 434267169837953979575090267226501548567417209838806375643091335106866632730008859164908377519273781228810290409161754094449605245122395207278986025758607814178505175976640511 rfl
  have hInt17 : (321020783016270657460275891950332113196104612887783551551291559843895131316664369328597053978008333936509582078497529207752191144361734577436064131763051143432851778756392837 : Int) * 1099511627776 ≤ (215442342484 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1204064829414065026366511176035711827117012134205747551493295994625248332370530755554168303689841249425208494996682061445663631656093244015911942032724080185821494824023359488 rfl
  have hBridge18 : (rup q11EdgeS005G002082P08AtanPositive.hi) = N3.frac (215442342484) 1099511627776 := root129_rup_cert (215442342484 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G002082P08AtanValue.lo = N3.frac (107721171241) (549755813888) := by simp only [q11EdgeS005G002082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G002082P08AtanValue.hi = N3.frac (53860585621) (274877906944) := by simp only [q11EdgeS005G002082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (215442342482 : Int) * 549755813888 = (107721171241 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G002082P08AtanPositive.lo) = q11EdgeS005G002082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (215442342484 : Int) * 274877906944 = (53860585621 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G002082P08AtanPositive.hi) = q11EdgeS005G002082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G002082P08 : EV := ⟨⟨((12643707019 : Rat) / 549755813888), ((12643707021 : Rat) / 549755813888)⟩, ⟨((129554798785 : Rat) / 1099511627776), ((259109597575 : Rat) / 2199023255552)⟩, ⟨((107721171241 : Rat) / 549755813888), ((53860585621 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS005G002082P08AtU_exact : edge q11EdgeS005G002082P08U q11EdgeS005G002082Y = q11EdgeS005G002082P08 := by
  refine q11Edge082_exact q11EdgeS005G002082P08U q11EdgeS005G002082Y q11EdgeS005G002082P08LogArgument q11EdgeS005G002082P08AtanArgument q11EdgeS005G002082P08LogValue q11EdgeS005G002082P08AtanValue q11EdgeS005G002082P08
    q11EdgeS005G002082P08LogArgument_exact q11EdgeS005G002082P08AtanArgument_exact q11EdgeS005G002082P08LogValue_exact q11EdgeS005G002082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G002082P08U = N3.frac (108074480916456815479) (493403098902687605000) := by simp only [q11EdgeS005G002082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 493403098902687605000 ≤ (108074480916456815479 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G002082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (98680619780537521 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 98680619780537521 ≤ (108896392327500000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G002082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G002082P08LogValue.lo = N3.frac (129554798785) (549755813888) := by simp only [q11EdgeS005G002082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G002082P08LogValue.hi = N3.frac (259109597575) (1099511627776) := by simp only [q11EdgeS005G002082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (129554798785 : Int) * (1099511627776 : Int) = (129554798785 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082P08LogValue.lo) = N3.frac (129554798785) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (259109597575 : Int) * (2199023255552 : Int) = (259109597575 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082P08LogValue.hi) = N3.frac (259109597575) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G002082P08AtanValue.lo = N3.frac (107721171241) (549755813888) := by simp only [q11EdgeS005G002082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G002082P08AtanValue.hi = N3.frac (53860585621) (274877906944) := by simp only [q11EdgeS005G002082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((129554798785 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-969956828991 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082P08LogValue.lo) - (1 : Rat)) = N3.frac (-969956828991) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (493403098902687605000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (542502444424216767994768916480000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (108074480916456815479 : Int) * (-969956828991 : Int) * (542502444424216767994768916480000 : Int) = (-104827580804574796329200844751689 : Int) * 493403098902687605000 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G002082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082P08LogValue.lo) - (1 : Rat))) = N3.frac (-104827580804574796329200844751689) (542502444424216767994768916480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (98680619780537521 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (1695320138825677399983652864 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (108896392327500000 : Int) * (107721171241 : Int) * (1695320138825677399983652864 : Int) = (366576466419929564169609375 : Int) * 98680619780537521 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G002082Y * q11EdgeS005G002082P08AtanValue.lo) = N3.frac (366576466419929564169609375) (1695320138825677399983652864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (542502444424216767994768916480000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1695320138825677399983652864 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (542502444424216767994768916480000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-104827580804574796329200844751689 : Int) * 1695320138825677399983652864 + (366576466419929564169609375 : Int) * 542502444424216767994768916480000) * (542502444424216767994768916480000 : Int) = (12476888449802664205074155248311 : Int) * 542502444424216767994768916480000 * 1695320138825677399983652864 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G002082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS005G002082Y * q11EdgeS005G002082P08AtanValue.lo)) = N3.frac (12476888449802664205074155248311) (542502444424216767994768916480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((259109597575 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1939913657977 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082P08LogValue.hi) - (1 : Rat)) = N3.frac (-1939913657977) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (493403098902687605000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (1085004888848433535989537832960000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (108074480916456815479 : Int) * (-1939913657977 : Int) * (1085004888848433535989537832960000 : Int) = (-209655161608609220253819405425983 : Int) * 493403098902687605000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G002082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082P08LogValue.hi) - (1 : Rat))) = N3.frac (-209655161608609220253819405425983) (1085004888848433535989537832960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (98680619780537521 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (847660069412838699991826432 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (108896392327500000 : Int) * (53860585621 : Int) * (847660069412838699991826432 : Int) = (183288233211666288214921875 : Int) * 98680619780537521 * 274877906944 := by decide +kernel
  have hBridge72 : (q11EdgeS005G002082Y * q11EdgeS005G002082P08AtanValue.hi) = N3.frac (183288233211666288214921875) (847660069412838699991826432) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1085004888848433535989537832960000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (847660069412838699991826432 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1085004888848433535989537832960000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-209655161608609220253819405425983 : Int) * 847660069412838699991826432 + (183288233211666288214921875 : Int) * 1085004888848433535989537832960000) * (1085004888848433535989537832960000 : Int) = (24953776902323628661280594574017 : Int) * 1085004888848433535989537832960000 * 847660069412838699991826432 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G002082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS005G002082Y * q11EdgeS005G002082P08AtanValue.hi)) = N3.frac (24953776902323628661280594574017) (1085004888848433535989537832960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (542502444424216767994768916480000 : Nat) := by decide +kernel
  have hInt79 : (25287414038 : Int) * 542502444424216767994768916480000 ≤ (12476888449802664205074155248311 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (12476888449802664205074155248311 : Int) * 1099511627776 < ((25287414038 : Int)+1) * 542502444424216767994768916480000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G002082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS005G002082Y * q11EdgeS005G002082P08AtanValue.lo))) = N3.frac (25287414038) 1099511627776 := root129_rdn_cert (25287414038 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1085004888848433535989537832960000 : Nat) := by decide +kernel
  have hInt83 : ((25287414042 : Int)-1) * 1085004888848433535989537832960000 < (24953776902323628661280594574017 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (24953776902323628661280594574017 : Int) * 1099511627776 ≤ (25287414042 : Int) * 1085004888848433535989537832960000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G002082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS005G002082Y * q11EdgeS005G002082P08AtanValue.hi))) = N3.frac (25287414042) 1099511627776 := root129_rup_cert (25287414042 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G002082P08.g.lo = N3.frac (12643707019) (549755813888) := by simp only [q11EdgeS005G002082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (25287414038 : Int) * 549755813888 = (12643707019 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G002082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS005G002082Y * q11EdgeS005G002082P08AtanValue.lo))) = q11EdgeS005G002082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G002082P08.g.hi = N3.frac (12643707021) (549755813888) := by simp only [q11EdgeS005G002082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (25287414042 : Int) * 549755813888 = (12643707021 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G002082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS005G002082Y * q11EdgeS005G002082P08AtanValue.hi))) = q11EdgeS005G002082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G002082P08.l.lo = N3.frac (129554798785) (1099511627776) := by simp only [q11EdgeS005G002082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (129554798785 : Int) * 1099511627776 = (129554798785 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082P08LogValue.lo) = q11EdgeS005G002082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G002082P08.l.hi = N3.frac (259109597575) (2199023255552) := by simp only [q11EdgeS005G002082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (259109597575 : Int) * 2199023255552 = (259109597575 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082P08LogValue.hi) = q11EdgeS005G002082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G002082P08.a.lo = N3.frac (107721171241) (549755813888) := by simp only [q11EdgeS005G002082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (107721171241 : Int) * 549755813888 = (107721171241 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G002082P08AtanValue.lo = q11EdgeS005G002082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G002082P08.a.hi = N3.frac (53860585621) (274877906944) := by simp only [q11EdgeS005G002082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (53860585621 : Int) * 274877906944 = (53860585621 : Int) * 274877906944 := by decide +kernel
  have hBridge115 : q11EdgeS005G002082P08AtanValue.hi = q11EdgeS005G002082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G002082P08_exact : edge (q11EdgeS005G002082X - pinnedEdge 8) q11EdgeS005G002082Y = q11EdgeS005G002082P08 := by
  rw [q11EdgeS005G002082P08U_exact]
  exact q11EdgeS005G002082P08AtU_exact

end Li2Lean.P0.Q11Data
end
