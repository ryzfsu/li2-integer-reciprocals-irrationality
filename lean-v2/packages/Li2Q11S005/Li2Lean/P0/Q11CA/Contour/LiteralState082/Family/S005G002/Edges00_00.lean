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

def q11EdgeS005G002082P00U : Rat := ((601477579819144420479 : Rat) / 493403098902687605000)
def q11EdgeS005G002082P00LogArgument : Rat := ((658235885573715269114537712283876754589441 : Rat) / 243446618006775326481245492220636025000000)
def q11EdgeS005G002082P00AtanArgument : Rat := ((66830842202127157831 : Rat) / 60497995737500000000)
theorem q11EdgeS005G002082P00U_exact : q11EdgeS005G002082X - pinnedEdge 0 = q11EdgeS005G002082P00U := by
  have hBridge1 : q11EdgeS005G002082X = N3.frac (724828354544816321729) (493403098902687605000) := by simp only [q11EdgeS005G002082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (493403098902687605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (493403098902687605000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((724828354544816321729 : Int) * 32 - (8 : Int) * 493403098902687605000) * (493403098902687605000 : Int) = (601477579819144420479 : Int) * 493403098902687605000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G002082X - pinnedEdge 0) = N3.frac (601477579819144420479) (493403098902687605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G002082P00U = N3.frac (601477579819144420479) (493403098902687605000) := by simp only [q11EdgeS005G002082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (493403098902687605000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (493403098902687605000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (601477579819144420479 : Int) * 493403098902687605000 = (601477579819144420479 : Int) * 493403098902687605000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G002082X - pinnedEdge 0) = q11EdgeS005G002082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G002082P00LogArgument_exact : q11EdgeS005G002082P00U ^ 2 + q11EdgeS005G002082Y ^ 2 = q11EdgeS005G002082P00LogArgument := by
  have hBridge1 : q11EdgeS005G002082P00U = N3.frac (601477579819144420479) (493403098902687605000) := by simp only [q11EdgeS005G002082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (493403098902687605000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (493403098902687605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (243446618006775326481245492220636025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (601477579819144420479 : Int) * (601477579819144420479 : Int) * (243446618006775326481245492220636025000000 : Int) = (361775279025095247433131462283876754589441 : Int) * 493403098902687605000 * 493403098902687605000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G002082P00U * q11EdgeS005G002082P00U) = N3.frac (361775279025095247433131462283876754589441) (243446618006775326481245492220636025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P00U ^ 2) = (q11EdgeS005G002082P00U * q11EdgeS005G002082P00U) := pow_two q11EdgeS005G002082P00U
  have hBridge8 : (q11EdgeS005G002082P00U ^ 2) = N3.frac (361775279025095247433131462283876754589441) (243446618006775326481245492220636025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((361775279025095247433131462283876754589441 : Int) * 9737864720271013059249819688825441 + (11858424261944800867256250000000000 : Int) * 243446618006775326481245492220636025000000) * (243446618006775326481245492220636025000000 : Int) = (658235885573715269114537712283876754589441 : Int) * 243446618006775326481245492220636025000000 * 9737864720271013059249819688825441 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G002082P00U ^ 2) + (q11EdgeS005G002082Y ^ 2)) = N3.frac (658235885573715269114537712283876754589441) (243446618006775326481245492220636025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G002082P00LogArgument = N3.frac (658235885573715269114537712283876754589441) (243446618006775326481245492220636025000000) := by simp only [q11EdgeS005G002082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (243446618006775326481245492220636025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (243446618006775326481245492220636025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (658235885573715269114537712283876754589441 : Int) * 243446618006775326481245492220636025000000 = (658235885573715269114537712283876754589441 : Int) * 243446618006775326481245492220636025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G002082P00U ^ 2) + (q11EdgeS005G002082Y ^ 2)) = q11EdgeS005G002082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G002082P00AtanArgument_exact : q11EdgeS005G002082P00U / q11EdgeS005G002082Y = q11EdgeS005G002082P00AtanArgument := by
  have hBridge1 : q11EdgeS005G002082P00U = N3.frac (601477579819144420479) (493403098902687605000) := by simp only [q11EdgeS005G002082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G002082Y = N3.frac (108896392327500000) (98680619780537521) := by simp only [q11EdgeS005G002082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (493403098902687605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (98680619780537521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (60497995737500000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (108896392327500000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (601477579819144420479 : Int) * 98680619780537521 * (60497995737500000000 : Int) = (66830842202127157831 : Int) * 493403098902687605000 * (108896392327500000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G002082P00U / q11EdgeS005G002082Y) = N3.frac (66830842202127157831) (60497995737500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G002082P00AtanArgument = N3.frac (66830842202127157831) (60497995737500000000) := by simp only [q11EdgeS005G002082P00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (60497995737500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (60497995737500000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (66830842202127157831 : Int) * 60497995737500000000 = (66830842202127157831 : Int) * 60497995737500000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G002082P00U / q11EdgeS005G002082Y) = q11EdgeS005G002082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G002082P00LogK : Int := 2
def q11EdgeS005G002082P00LogDown : Rat := ((185805109949 : Rat) / 274877906944)
def q11EdgeS005G002082P00LogUp : Rat := ((743220439797 : Rat) / 1099511627776)
def q11EdgeS005G002082P00LogY : Rat := ((-89072796995 : Rat) / 460683016893)
theorem q11EdgeS005G002082P00LogK_exact : logRed q11EdgeS005G002082P00LogArgument = q11EdgeS005G002082P00LogK := by
  have hBridge1 : q11EdgeS005G002082P00LogArgument = N3.frac (658235885573715269114537712283876754589441) (243446618006775326481245492220636025000000) := by simp only [q11EdgeS005G002082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (243446618006775326481245492220636025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-68204299841838284403012435464169262899839 : Int) * 658235885573715269114537712283876754589441 + (184412164251458932896372203386666805032942 : Int) * 243446618006775326481245492220636025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G002082P00LogArgument.num = (658235885573715269114537712283876754589441 : Int) ∧ q11EdgeS005G002082P00LogArgument.den = (243446618006775326481245492220636025000000 : Nat) := N3.canonical hInt2 (-68204299841838284403012435464169262899839) (184412164251458932896372203386666805032942) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 658235885573715269114537712283876754589441 := by decide +kernel
  have hInt6 : (658235885573715269114537712283876754589441 : Nat) < 2 ^ (138 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 658235885573715269114537712283876754589441 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 137 ≤ 243446618006775326481245492220636025000000 := by decide +kernel
  have hInt9 : (243446618006775326481245492220636025000000 : Nat) < 2 ^ (137 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 243446618006775326481245492220636025000000 = 137 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (243446618006775326481245492220636025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (486893236013550652962490984441272050000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (658235885573715269114537712283876754589441 : Int) * 1 * (486893236013550652962490984441272050000000 : Int) = (658235885573715269114537712283876754589441 : Int) * 243446618006775326481245492220636025000000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G002082P00LogArgument / pow2z (1 : Int)) = N3.frac (658235885573715269114537712283876754589441) (486893236013550652962490984441272050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3 : Int) := by decide +kernel
  have hInt40 : 0 < (486893236013550652962490984441272050000000 : Int) := by decide +kernel
  have hInt41 : (4 : Int) * 486893236013550652962490984441272050000000 < (658235885573715269114537712283876754589441 : Int) * 3 := by decide +kernel
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS005G002082P00LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (138 : Int) - 137 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G002082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G002082P00LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 658235885573715269114537712283876754589441 : Int) - (Nat.log2 243446618006775326481245492220636025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS005G002082P00LogArgument (1) he hBridge42
theorem q11EdgeS005G002082P00LogDown_exact : rdn (q11EdgeS005G002082P00LogArgument / pow2z q11EdgeS005G002082P00LogK) = q11EdgeS005G002082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G002082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS005G002082P00LogK]
  have hBridge8 : pow2z q11EdgeS005G002082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082P00LogArgument = N3.frac (658235885573715269114537712283876754589441) (243446618006775326481245492220636025000000) := by simp only [q11EdgeS005G002082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (243446618006775326481245492220636025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (973786472027101305924981968882544100000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (658235885573715269114537712283876754589441 : Int) * 1 * (973786472027101305924981968882544100000000 : Int) = (658235885573715269114537712283876754589441 : Int) * 243446618006775326481245492220636025000000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G002082P00LogArgument / pow2z q11EdgeS005G002082P00LogK) = N3.frac (658235885573715269114537712283876754589441) (973786472027101305924981968882544100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (973786472027101305924981968882544100000000 : Nat) := by decide +kernel
  have hInt17 : (743220439796 : Int) * 973786472027101305924981968882544100000000 ≤ (658235885573715269114537712283876754589441 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (658235885573715269114537712283876754589441 : Int) * 1099511627776 < ((743220439796 : Int)+1) * 973786472027101305924981968882544100000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G002082P00LogArgument / pow2z q11EdgeS005G002082P00LogK)) = N3.frac (743220439796) 1099511627776 := root129_rdn_cert (743220439796 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G002082P00LogDown = N3.frac (185805109949) (274877906944) := by simp only [q11EdgeS005G002082P00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (743220439796 : Int) * 274877906944 = (185805109949 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G002082P00LogArgument / pow2z q11EdgeS005G002082P00LogK)) = q11EdgeS005G002082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G002082P00LogUp_exact : rup (q11EdgeS005G002082P00LogArgument / pow2z q11EdgeS005G002082P00LogK) = q11EdgeS005G002082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G002082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS005G002082P00LogK]
  have hBridge8 : pow2z q11EdgeS005G002082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082P00LogArgument = N3.frac (658235885573715269114537712283876754589441) (243446618006775326481245492220636025000000) := by simp only [q11EdgeS005G002082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (243446618006775326481245492220636025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (973786472027101305924981968882544100000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (658235885573715269114537712283876754589441 : Int) * 1 * (973786472027101305924981968882544100000000 : Int) = (658235885573715269114537712283876754589441 : Int) * 243446618006775326481245492220636025000000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G002082P00LogArgument / pow2z q11EdgeS005G002082P00LogK) = N3.frac (658235885573715269114537712283876754589441) (973786472027101305924981968882544100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (973786472027101305924981968882544100000000 : Nat) := by decide +kernel
  have hInt17 : ((743220439797 : Int)-1) * 973786472027101305924981968882544100000000 < (658235885573715269114537712283876754589441 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (658235885573715269114537712283876754589441 : Int) * 1099511627776 ≤ (743220439797 : Int) * 973786472027101305924981968882544100000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G002082P00LogArgument / pow2z q11EdgeS005G002082P00LogK)) = N3.frac (743220439797) 1099511627776 := root129_rup_cert (743220439797 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G002082P00LogUp = N3.frac (743220439797) (1099511627776) := by simp only [q11EdgeS005G002082P00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (743220439797 : Int) * 1099511627776 = (743220439797 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G002082P00LogArgument / pow2z q11EdgeS005G002082P00LogK)) = q11EdgeS005G002082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G002082P00LogY_exact : logCoordinate q11EdgeS005G002082P00LogDown = q11EdgeS005G002082P00LogY := by
  have hBridge1 : q11EdgeS005G002082P00LogDown = N3.frac (185805109949) (274877906944) := by simp only [q11EdgeS005G002082P00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((185805109949 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-89072796995 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G002082P00LogDown - (1 : Rat)) = N3.frac (-89072796995) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((185805109949 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (460683016893 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G002082P00LogDown + (1 : Rat)) = N3.frac (460683016893) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (460683016893 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (460683016893 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-89072796995 : Int) * 274877906944 * (460683016893 : Int) = (-89072796995 : Int) * 274877906944 * (460683016893 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G002082P00LogDown - (1 : Rat)) / (q11EdgeS005G002082P00LogDown + (1 : Rat))) = N3.frac (-89072796995) (460683016893) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G002082P00LogDown = ((q11EdgeS005G002082P00LogDown - (1 : Rat)) / (q11EdgeS005G002082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G002082P00LogDown = N3.frac (-89072796995) (460683016893) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G002082P00LogY = N3.frac (-89072796995) (460683016893) := by simp only [q11EdgeS005G002082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (460683016893 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (460683016893 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-89072796995 : Int) * 460683016893 = (-89072796995 : Int) * 460683016893 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G002082P00LogDown = q11EdgeS005G002082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G002082P00LogH0 : Rat := ((4796410342488572140598046521688277469791858392732317183407792655724011905312959893067640140074329734273595967726576164 : Rat) / 4736032867918137263268718296588519171701331919042673639231585849984325254389325239700379431815890390455916327738764739)
def q11EdgeS005G002082P00LogH1 : Rat := ((7610001876552057020508325115580995289607819011965185361763183218385081291984918571478625964057 : Rat) / 22315689149928124316202206777596697334593777303482250644522161534904677570314182165754124383211)
def q11EdgeS005G002082P00LogH2 : Rat := ((108041103179579734815715187196472025913981486289938953028435294355650464 : Rat) / 525745910263420506601246802982756586991602065148911382336068081772081695)
def q11EdgeS005G002082P00LogH3 : Rat := ((510298509547298496615396613894261267704957335911 : Rat) / 3468163267755896610570613278923883844465697981277)
def q11EdgeS005G002082P00LogH4 : Rat := ((267324770118956631819796 : Rat) / 2334517262589997357107939)
def q11EdgeS005G002082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G002082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G002082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G002082P00LogP1 : Rat := ((7933963164512481030025 : Rat) / 212228842053636123373449)
def q11EdgeS005G002082P00LogP2 : Rat := ((62947771495840902125196892804335484951500625 : Rat) / 45041081399427228708709263362647842135918155601)
def q11EdgeS005G002082P00LogP3 : Rat := ((499425300336150435439808344281500512233577645386580427469431265625 : Rat) / 9559016550244009210931760054231937945301855729980206951564874214037849)
def q11EdgeS005G002082P00LogP4 : Rat := ((3962421936292600364678814896646800354874309603493012636564370324280688376708439375390625 : Rat) / 2028699013629829483291109707054245212235797936680204604047469230445879779119471105977647671201)
def q11EdgeS005G002082P00LogP5 : Rat := ((31437709684801712094439570845846470820564766408531529704897082121574565858370624018787973091147955136728515625 : Rat) / 430548442538012478478974390598956288336484719912970330839235077271302295853575021790943584710535490041446938885342249)
def q11EdgeS005G002082P00LogP6 : Rat := ((249425630615854064242310943816956113231960070220687870452492998254510116131886117810697398096741555930562113695291556896289306640625 : Rat) / 91374797407838878671357811053083524885780428805452820842212256742091768992965203117292034013174320959800107550374047611461675644252804546801)
theorem q11EdgeS005G002082P00LogH6_exact : hsum (q11EdgeS005G002082P00LogY ^ 2) 6 0 = q11EdgeS005G002082P00LogH6 := by
  have hBridge1 : q11EdgeS005G002082P00LogY = N3.frac (-89072796995) (460683016893) := by simp only [q11EdgeS005G002082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (460683016893 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (460683016893 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (212228842053636123373449 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-89072796995 : Int) * (-89072796995 : Int) * (212228842053636123373449 : Int) = (7933963164512481030025 : Int) * 460683016893 * 460683016893 := by decide +kernel
  have hBridge6 : (q11EdgeS005G002082P00LogY * q11EdgeS005G002082P00LogY) = N3.frac (7933963164512481030025) (212228842053636123373449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P00LogY ^ 2) = (q11EdgeS005G002082P00LogY * q11EdgeS005G002082P00LogY) := pow_two q11EdgeS005G002082P00LogY
  have hBridge8 : (q11EdgeS005G002082P00LogY ^ 2) = N3.frac (7933963164512481030025) (212228842053636123373449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082P00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G002082P00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G002082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G002082P00LogH5_exact : hsum (q11EdgeS005G002082P00LogY ^ 2) 5 1 = q11EdgeS005G002082P00LogH5 := by
  have hBridge1 : q11EdgeS005G002082P00LogY = N3.frac (-89072796995) (460683016893) := by simp only [q11EdgeS005G002082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (460683016893 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (460683016893 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (212228842053636123373449 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-89072796995 : Int) * (-89072796995 : Int) * (212228842053636123373449 : Int) = (7933963164512481030025 : Int) * 460683016893 * 460683016893 := by decide +kernel
  have hBridge6 : (q11EdgeS005G002082P00LogY * q11EdgeS005G002082P00LogY) = N3.frac (7933963164512481030025) (212228842053636123373449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P00LogY ^ 2) = (q11EdgeS005G002082P00LogY * q11EdgeS005G002082P00LogY) := pow_two q11EdgeS005G002082P00LogY
  have hBridge8 : (q11EdgeS005G002082P00LogY ^ 2) = N3.frac (7933963164512481030025) (212228842053636123373449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082P00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G002082P00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G002082P00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G002082P00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (212228842053636123373449 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7933963164512481030025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 212228842053636123373449 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G002082P00LogY ^ 2) * q11EdgeS005G002082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G002082P00LogY ^ 2) * q11EdgeS005G002082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G002082P00LogY ^ 2) * q11EdgeS005G002082P00LogH6)) = q11EdgeS005G002082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G002082P00LogY ^ 2) 5 0 q11EdgeS005G002082P00LogH6 q11EdgeS005G002082P00LogH5 q11EdgeS005G002082P00LogH6_exact hBridge32
theorem q11EdgeS005G002082P00LogH4_exact : hsum (q11EdgeS005G002082P00LogY ^ 2) 4 2 = q11EdgeS005G002082P00LogH4 := by
  have hBridge1 : q11EdgeS005G002082P00LogY = N3.frac (-89072796995) (460683016893) := by simp only [q11EdgeS005G002082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (460683016893 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (460683016893 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (212228842053636123373449 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-89072796995 : Int) * (-89072796995 : Int) * (212228842053636123373449 : Int) = (7933963164512481030025 : Int) * 460683016893 * 460683016893 := by decide +kernel
  have hBridge6 : (q11EdgeS005G002082P00LogY * q11EdgeS005G002082P00LogY) = N3.frac (7933963164512481030025) (212228842053636123373449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P00LogY ^ 2) = (q11EdgeS005G002082P00LogY * q11EdgeS005G002082P00LogY) := pow_two q11EdgeS005G002082P00LogY
  have hBridge8 : (q11EdgeS005G002082P00LogY ^ 2) = N3.frac (7933963164512481030025) (212228842053636123373449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082P00LogH4 = N3.frac (267324770118956631819796) (2334517262589997357107939) := by simp only [q11EdgeS005G002082P00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G002082P00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G002082P00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (212228842053636123373449 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2334517262589997357107939 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7933963164512481030025 : Int) * (1 : Int) * (2334517262589997357107939 : Int) = (7933963164512481030025 : Int) * 212228842053636123373449 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G002082P00LogY ^ 2) * q11EdgeS005G002082P00LogH5) = N3.frac (7933963164512481030025) (2334517262589997357107939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2334517262589997357107939 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2334517262589997357107939 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2334517262589997357107939 + (7933963164512481030025 : Int) * 9) * (2334517262589997357107939 : Int) = (267324770118956631819796 : Int) * 9 * 2334517262589997357107939 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G002082P00LogY ^ 2) * q11EdgeS005G002082P00LogH5)) = N3.frac (267324770118956631819796) (2334517262589997357107939) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2334517262589997357107939 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2334517262589997357107939 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (267324770118956631819796 : Int) * 2334517262589997357107939 = (267324770118956631819796 : Int) * 2334517262589997357107939 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G002082P00LogY ^ 2) * q11EdgeS005G002082P00LogH5)) = q11EdgeS005G002082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G002082P00LogY ^ 2) 4 1 q11EdgeS005G002082P00LogH5 q11EdgeS005G002082P00LogH4 q11EdgeS005G002082P00LogH5_exact hBridge32
theorem q11EdgeS005G002082P00LogH3_exact : hsum (q11EdgeS005G002082P00LogY ^ 2) 3 3 = q11EdgeS005G002082P00LogH3 := by
  have hBridge1 : q11EdgeS005G002082P00LogY = N3.frac (-89072796995) (460683016893) := by simp only [q11EdgeS005G002082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (460683016893 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (460683016893 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (212228842053636123373449 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-89072796995 : Int) * (-89072796995 : Int) * (212228842053636123373449 : Int) = (7933963164512481030025 : Int) * 460683016893 * 460683016893 := by decide +kernel
  have hBridge6 : (q11EdgeS005G002082P00LogY * q11EdgeS005G002082P00LogY) = N3.frac (7933963164512481030025) (212228842053636123373449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P00LogY ^ 2) = (q11EdgeS005G002082P00LogY * q11EdgeS005G002082P00LogY) := pow_two q11EdgeS005G002082P00LogY
  have hBridge8 : (q11EdgeS005G002082P00LogY ^ 2) = N3.frac (7933963164512481030025) (212228842053636123373449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082P00LogH3 = N3.frac (510298509547298496615396613894261267704957335911) (3468163267755896610570613278923883844465697981277) := by simp only [q11EdgeS005G002082P00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G002082P00LogH4 = N3.frac (267324770118956631819796) (2334517262589997357107939) := by simp only [q11EdgeS005G002082P00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (212228842053636123373449 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2334517262589997357107939 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (495451895393699515795801896989126263495099711611 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7933963164512481030025 : Int) * (267324770118956631819796 : Int) * (495451895393699515795801896989126263495099711611 : Int) = (2120944879085568688513530986447857744265374900 : Int) * 212228842053636123373449 * 2334517262589997357107939 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G002082P00LogY ^ 2) * q11EdgeS005G002082P00LogH4) = N3.frac (2120944879085568688513530986447857744265374900) (495451895393699515795801896989126263495099711611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (495451895393699515795801896989126263495099711611 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (3468163267755896610570613278923883844465697981277 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 495451895393699515795801896989126263495099711611 + (2120944879085568688513530986447857744265374900 : Int) * 7) * (3468163267755896610570613278923883844465697981277 : Int) = (510298509547298496615396613894261267704957335911 : Int) * 7 * 495451895393699515795801896989126263495099711611 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G002082P00LogY ^ 2) * q11EdgeS005G002082P00LogH4)) = N3.frac (510298509547298496615396613894261267704957335911) (3468163267755896610570613278923883844465697981277) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3468163267755896610570613278923883844465697981277 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3468163267755896610570613278923883844465697981277 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (510298509547298496615396613894261267704957335911 : Int) * 3468163267755896610570613278923883844465697981277 = (510298509547298496615396613894261267704957335911 : Int) * 3468163267755896610570613278923883844465697981277 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G002082P00LogY ^ 2) * q11EdgeS005G002082P00LogH4)) = q11EdgeS005G002082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G002082P00LogY ^ 2) 3 2 q11EdgeS005G002082P00LogH4 q11EdgeS005G002082P00LogH3 q11EdgeS005G002082P00LogH4_exact hBridge32
theorem q11EdgeS005G002082P00LogH2_exact : hsum (q11EdgeS005G002082P00LogY ^ 2) 2 4 = q11EdgeS005G002082P00LogH2 := by
  have hBridge1 : q11EdgeS005G002082P00LogY = N3.frac (-89072796995) (460683016893) := by simp only [q11EdgeS005G002082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (460683016893 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (460683016893 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (212228842053636123373449 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-89072796995 : Int) * (-89072796995 : Int) * (212228842053636123373449 : Int) = (7933963164512481030025 : Int) * 460683016893 * 460683016893 := by decide +kernel
  have hBridge6 : (q11EdgeS005G002082P00LogY * q11EdgeS005G002082P00LogY) = N3.frac (7933963164512481030025) (212228842053636123373449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P00LogY ^ 2) = (q11EdgeS005G002082P00LogY * q11EdgeS005G002082P00LogY) := pow_two q11EdgeS005G002082P00LogY
  have hBridge8 : (q11EdgeS005G002082P00LogY ^ 2) = N3.frac (7933963164512481030025) (212228842053636123373449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082P00LogH2 = N3.frac (108041103179579734815715187196472025913981486289938953028435294355650464) (525745910263420506601246802982756586991602065148911382336068081772081695) := by simp only [q11EdgeS005G002082P00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G002082P00LogH3 = N3.frac (510298509547298496615396613894261267704957335911) (3468163267755896610570613278923883844465697981277) := by simp only [q11EdgeS005G002082P00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (212228842053636123373449 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3468163267755896610570613278923883844465697981277 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (105149182052684101320249360596551317398320413029782276467213616354416339 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7933963164512481030025 : Int) * (510298509547298496615396613894261267704957335911 : Int) * (105149182052684101320249360596551317398320413029782276467213616354416339 : Int) = (578384225379126699093165319984141703132214652031335312244335600246825 : Int) * 212228842053636123373449 * 3468163267755896610570613278923883844465697981277 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G002082P00LogY ^ 2) * q11EdgeS005G002082P00LogH3) = N3.frac (578384225379126699093165319984141703132214652031335312244335600246825) (105149182052684101320249360596551317398320413029782276467213616354416339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (105149182052684101320249360596551317398320413029782276467213616354416339 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (525745910263420506601246802982756586991602065148911382336068081772081695 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 105149182052684101320249360596551317398320413029782276467213616354416339 + (578384225379126699093165319984141703132214652031335312244335600246825 : Int) * 5) * (525745910263420506601246802982756586991602065148911382336068081772081695 : Int) = (108041103179579734815715187196472025913981486289938953028435294355650464 : Int) * 5 * 105149182052684101320249360596551317398320413029782276467213616354416339 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G002082P00LogY ^ 2) * q11EdgeS005G002082P00LogH3)) = N3.frac (108041103179579734815715187196472025913981486289938953028435294355650464) (525745910263420506601246802982756586991602065148911382336068081772081695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (525745910263420506601246802982756586991602065148911382336068081772081695 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (525745910263420506601246802982756586991602065148911382336068081772081695 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (108041103179579734815715187196472025913981486289938953028435294355650464 : Int) * 525745910263420506601246802982756586991602065148911382336068081772081695 = (108041103179579734815715187196472025913981486289938953028435294355650464 : Int) * 525745910263420506601246802982756586991602065148911382336068081772081695 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G002082P00LogY ^ 2) * q11EdgeS005G002082P00LogH3)) = q11EdgeS005G002082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G002082P00LogY ^ 2) 2 3 q11EdgeS005G002082P00LogH3 q11EdgeS005G002082P00LogH2 q11EdgeS005G002082P00LogH3_exact hBridge32
theorem q11EdgeS005G002082P00LogH1_exact : hsum (q11EdgeS005G002082P00LogY ^ 2) 1 5 = q11EdgeS005G002082P00LogH1 := by
  have hBridge1 : q11EdgeS005G002082P00LogY = N3.frac (-89072796995) (460683016893) := by simp only [q11EdgeS005G002082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (460683016893 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (460683016893 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (212228842053636123373449 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-89072796995 : Int) * (-89072796995 : Int) * (212228842053636123373449 : Int) = (7933963164512481030025 : Int) * 460683016893 * 460683016893 := by decide +kernel
  have hBridge6 : (q11EdgeS005G002082P00LogY * q11EdgeS005G002082P00LogY) = N3.frac (7933963164512481030025) (212228842053636123373449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P00LogY ^ 2) = (q11EdgeS005G002082P00LogY * q11EdgeS005G002082P00LogY) := pow_two q11EdgeS005G002082P00LogY
  have hBridge8 : (q11EdgeS005G002082P00LogY ^ 2) = N3.frac (7933963164512481030025) (212228842053636123373449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082P00LogH1 = N3.frac (7610001876552057020508325115580995289607819011965185361763183218385081291984918571478625964057) (22315689149928124316202206777596697334593777303482250644522161534904677570314182165754124383211) := by simp only [q11EdgeS005G002082P00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G002082P00LogH2 = N3.frac (108041103179579734815715187196472025913981486289938953028435294355650464) (525745910263420506601246802982756586991602065148911382336068081772081695) := by simp only [q11EdgeS005G002082P00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (212228842053636123373449 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (525745910263420506601246802982756586991602065148911382336068081772081695 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (22315689149928124316202206777596697334593777303482250644522161534904677570314182165754124383211 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7933963164512481030025 : Int) * (108041103179579734815715187196472025913981486289938953028435294355650464 : Int) * (22315689149928124316202206777596697334593777303482250644522161534904677570314182165754124383211 : Int) = (171438826576015581774256189715429511409893244137768480255796040083522101880191182893917836320 : Int) * 212228842053636123373449 * 525745910263420506601246802982756586991602065148911382336068081772081695 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G002082P00LogY ^ 2) * q11EdgeS005G002082P00LogH2) = N3.frac (171438826576015581774256189715429511409893244137768480255796040083522101880191182893917836320) (22315689149928124316202206777596697334593777303482250644522161534904677570314182165754124383211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (22315689149928124316202206777596697334593777303482250644522161534904677570314182165754124383211 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (22315689149928124316202206777596697334593777303482250644522161534904677570314182165754124383211 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 22315689149928124316202206777596697334593777303482250644522161534904677570314182165754124383211 + (171438826576015581774256189715429511409893244137768480255796040083522101880191182893917836320 : Int) * 3) * (22315689149928124316202206777596697334593777303482250644522161534904677570314182165754124383211 : Int) = (7610001876552057020508325115580995289607819011965185361763183218385081291984918571478625964057 : Int) * 3 * 22315689149928124316202206777596697334593777303482250644522161534904677570314182165754124383211 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G002082P00LogY ^ 2) * q11EdgeS005G002082P00LogH2)) = N3.frac (7610001876552057020508325115580995289607819011965185361763183218385081291984918571478625964057) (22315689149928124316202206777596697334593777303482250644522161534904677570314182165754124383211) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22315689149928124316202206777596697334593777303482250644522161534904677570314182165754124383211 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (22315689149928124316202206777596697334593777303482250644522161534904677570314182165754124383211 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (7610001876552057020508325115580995289607819011965185361763183218385081291984918571478625964057 : Int) * 22315689149928124316202206777596697334593777303482250644522161534904677570314182165754124383211 = (7610001876552057020508325115580995289607819011965185361763183218385081291984918571478625964057 : Int) * 22315689149928124316202206777596697334593777303482250644522161534904677570314182165754124383211 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G002082P00LogY ^ 2) * q11EdgeS005G002082P00LogH2)) = q11EdgeS005G002082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G002082P00LogY ^ 2) 1 4 q11EdgeS005G002082P00LogH2 q11EdgeS005G002082P00LogH1 q11EdgeS005G002082P00LogH2_exact hBridge32
theorem q11EdgeS005G002082P00LogH0_exact : hsum (q11EdgeS005G002082P00LogY ^ 2) 0 6 = q11EdgeS005G002082P00LogH0 := by
  have hBridge1 : q11EdgeS005G002082P00LogY = N3.frac (-89072796995) (460683016893) := by simp only [q11EdgeS005G002082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (460683016893 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (460683016893 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (212228842053636123373449 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-89072796995 : Int) * (-89072796995 : Int) * (212228842053636123373449 : Int) = (7933963164512481030025 : Int) * 460683016893 * 460683016893 := by decide +kernel
  have hBridge6 : (q11EdgeS005G002082P00LogY * q11EdgeS005G002082P00LogY) = N3.frac (7933963164512481030025) (212228842053636123373449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P00LogY ^ 2) = (q11EdgeS005G002082P00LogY * q11EdgeS005G002082P00LogY) := pow_two q11EdgeS005G002082P00LogY
  have hBridge8 : (q11EdgeS005G002082P00LogY ^ 2) = N3.frac (7933963164512481030025) (212228842053636123373449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082P00LogH0 = N3.frac (4796410342488572140598046521688277469791858392732317183407792655724011905312959893067640140074329734273595967726576164) (4736032867918137263268718296588519171701331919042673639231585849984325254389325239700379431815890390455916327738764739) := by simp only [q11EdgeS005G002082P00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G002082P00LogH1 = N3.frac (7610001876552057020508325115580995289607819011965185361763183218385081291984918571478625964057) (22315689149928124316202206777596697334593777303482250644522161534904677570314182165754124383211) := by simp only [q11EdgeS005G002082P00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (212228842053636123373449 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (22315689149928124316202206777596697334593777303482250644522161534904677570314182165754124383211 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4736032867918137263268718296588519171701331919042673639231585849984325254389325239700379431815890390455916327738764739 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7933963164512481030025 : Int) * (7610001876552057020508325115580995289607819011965185361763183218385081291984918571478625964057 : Int) * (4736032867918137263268718296588519171701331919042673639231585849984325254389325239700379431815890390455916327738764739 : Int) = (60377474570434877329328225099758298090526473689643544176206805739686650923634653367260708258439343817679639987811425 : Int) * 212228842053636123373449 * 22315689149928124316202206777596697334593777303482250644522161534904677570314182165754124383211 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G002082P00LogY ^ 2) * q11EdgeS005G002082P00LogH1) = N3.frac (60377474570434877329328225099758298090526473689643544176206805739686650923634653367260708258439343817679639987811425) (4736032867918137263268718296588519171701331919042673639231585849984325254389325239700379431815890390455916327738764739) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4736032867918137263268718296588519171701331919042673639231585849984325254389325239700379431815890390455916327738764739 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (4736032867918137263268718296588519171701331919042673639231585849984325254389325239700379431815890390455916327738764739 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 4736032867918137263268718296588519171701331919042673639231585849984325254389325239700379431815890390455916327738764739 + (60377474570434877329328225099758298090526473689643544176206805739686650923634653367260708258439343817679639987811425 : Int) * 1) * (4736032867918137263268718296588519171701331919042673639231585849984325254389325239700379431815890390455916327738764739 : Int) = (4796410342488572140598046521688277469791858392732317183407792655724011905312959893067640140074329734273595967726576164 : Int) * 1 * 4736032867918137263268718296588519171701331919042673639231585849984325254389325239700379431815890390455916327738764739 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G002082P00LogY ^ 2) * q11EdgeS005G002082P00LogH1)) = N3.frac (4796410342488572140598046521688277469791858392732317183407792655724011905312959893067640140074329734273595967726576164) (4736032867918137263268718296588519171701331919042673639231585849984325254389325239700379431815890390455916327738764739) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4736032867918137263268718296588519171701331919042673639231585849984325254389325239700379431815890390455916327738764739 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4736032867918137263268718296588519171701331919042673639231585849984325254389325239700379431815890390455916327738764739 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4796410342488572140598046521688277469791858392732317183407792655724011905312959893067640140074329734273595967726576164 : Int) * 4736032867918137263268718296588519171701331919042673639231585849984325254389325239700379431815890390455916327738764739 = (4796410342488572140598046521688277469791858392732317183407792655724011905312959893067640140074329734273595967726576164 : Int) * 4736032867918137263268718296588519171701331919042673639231585849984325254389325239700379431815890390455916327738764739 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G002082P00LogY ^ 2) * q11EdgeS005G002082P00LogH1)) = q11EdgeS005G002082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G002082P00LogY ^ 2) 0 5 q11EdgeS005G002082P00LogH1 q11EdgeS005G002082P00LogH0 q11EdgeS005G002082P00LogH1_exact hBridge32
theorem q11EdgeS005G002082P00LogP0_exact : (q11EdgeS005G002082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G002082P00LogP0 := by
  have hBridge1 : q11EdgeS005G002082P00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G002082P00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G002082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G002082P00LogP1_exact : (q11EdgeS005G002082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G002082P00LogP1 := by
  have hBridge1 : q11EdgeS005G002082P00LogP1 = N3.frac (7933963164512481030025) (212228842053636123373449) := by simp only [q11EdgeS005G002082P00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G002082P00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G002082P00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G002082P00LogY = N3.frac (-89072796995) (460683016893) := by simp only [q11EdgeS005G002082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (460683016893 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (460683016893 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (212228842053636123373449 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-89072796995 : Int) * (-89072796995 : Int) * (212228842053636123373449 : Int) = (7933963164512481030025 : Int) * 460683016893 * 460683016893 := by decide +kernel
  have hBridge8 : (q11EdgeS005G002082P00LogY * q11EdgeS005G002082P00LogY) = N3.frac (7933963164512481030025) (212228842053636123373449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082P00LogY ^ 2) = (q11EdgeS005G002082P00LogY * q11EdgeS005G002082P00LogY) := pow_two q11EdgeS005G002082P00LogY
  have hBridge10 : (q11EdgeS005G002082P00LogY ^ 2) = N3.frac (7933963164512481030025) (212228842053636123373449) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (212228842053636123373449 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (212228842053636123373449 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (7933963164512481030025 : Int) * (212228842053636123373449 : Int) = (7933963164512481030025 : Int) * 1 * 212228842053636123373449 := by decide +kernel
  have hBridge15 : (q11EdgeS005G002082P00LogP0 * (q11EdgeS005G002082P00LogY ^ 2)) = N3.frac (7933963164512481030025) (212228842053636123373449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (212228842053636123373449 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (212228842053636123373449 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (7933963164512481030025 : Int) * 212228842053636123373449 = (7933963164512481030025 : Int) * 212228842053636123373449 := by decide +kernel
  have hBridge19 : (q11EdgeS005G002082P00LogP0 * (q11EdgeS005G002082P00LogY ^ 2)) = q11EdgeS005G002082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082P00LogY ^ 2) 0 q11EdgeS005G002082P00LogP0 q11EdgeS005G002082P00LogP1 q11EdgeS005G002082P00LogP0_exact hBridge19
theorem q11EdgeS005G002082P00LogP2_exact : (q11EdgeS005G002082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G002082P00LogP2 := by
  have hBridge1 : q11EdgeS005G002082P00LogP2 = N3.frac (62947771495840902125196892804335484951500625) (45041081399427228708709263362647842135918155601) := by simp only [q11EdgeS005G002082P00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G002082P00LogP1 = N3.frac (7933963164512481030025) (212228842053636123373449) := by simp only [q11EdgeS005G002082P00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G002082P00LogY = N3.frac (-89072796995) (460683016893) := by simp only [q11EdgeS005G002082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (460683016893 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (460683016893 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (212228842053636123373449 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-89072796995 : Int) * (-89072796995 : Int) * (212228842053636123373449 : Int) = (7933963164512481030025 : Int) * 460683016893 * 460683016893 := by decide +kernel
  have hBridge8 : (q11EdgeS005G002082P00LogY * q11EdgeS005G002082P00LogY) = N3.frac (7933963164512481030025) (212228842053636123373449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082P00LogY ^ 2) = (q11EdgeS005G002082P00LogY * q11EdgeS005G002082P00LogY) := pow_two q11EdgeS005G002082P00LogY
  have hBridge10 : (q11EdgeS005G002082P00LogY ^ 2) = N3.frac (7933963164512481030025) (212228842053636123373449) := hBridge9.trans hBridge8
  have hInt11 : (212228842053636123373449 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (212228842053636123373449 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (45041081399427228708709263362647842135918155601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7933963164512481030025 : Int) * (7933963164512481030025 : Int) * (45041081399427228708709263362647842135918155601 : Int) = (62947771495840902125196892804335484951500625 : Int) * 212228842053636123373449 * 212228842053636123373449 := by decide +kernel
  have hBridge15 : (q11EdgeS005G002082P00LogP1 * (q11EdgeS005G002082P00LogY ^ 2)) = N3.frac (62947771495840902125196892804335484951500625) (45041081399427228708709263362647842135918155601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (45041081399427228708709263362647842135918155601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (45041081399427228708709263362647842135918155601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (62947771495840902125196892804335484951500625 : Int) * 45041081399427228708709263362647842135918155601 = (62947771495840902125196892804335484951500625 : Int) * 45041081399427228708709263362647842135918155601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G002082P00LogP1 * (q11EdgeS005G002082P00LogY ^ 2)) = q11EdgeS005G002082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082P00LogY ^ 2) 1 q11EdgeS005G002082P00LogP1 q11EdgeS005G002082P00LogP2 q11EdgeS005G002082P00LogP1_exact hBridge19
theorem q11EdgeS005G002082P00LogP3_exact : (q11EdgeS005G002082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G002082P00LogP3 := by
  have hBridge1 : q11EdgeS005G002082P00LogP3 = N3.frac (499425300336150435439808344281500512233577645386580427469431265625) (9559016550244009210931760054231937945301855729980206951564874214037849) := by simp only [q11EdgeS005G002082P00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G002082P00LogP2 = N3.frac (62947771495840902125196892804335484951500625) (45041081399427228708709263362647842135918155601) := by simp only [q11EdgeS005G002082P00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G002082P00LogY = N3.frac (-89072796995) (460683016893) := by simp only [q11EdgeS005G002082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (460683016893 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (460683016893 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (212228842053636123373449 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-89072796995 : Int) * (-89072796995 : Int) * (212228842053636123373449 : Int) = (7933963164512481030025 : Int) * 460683016893 * 460683016893 := by decide +kernel
  have hBridge8 : (q11EdgeS005G002082P00LogY * q11EdgeS005G002082P00LogY) = N3.frac (7933963164512481030025) (212228842053636123373449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082P00LogY ^ 2) = (q11EdgeS005G002082P00LogY * q11EdgeS005G002082P00LogY) := pow_two q11EdgeS005G002082P00LogY
  have hBridge10 : (q11EdgeS005G002082P00LogY ^ 2) = N3.frac (7933963164512481030025) (212228842053636123373449) := hBridge9.trans hBridge8
  have hInt11 : (45041081399427228708709263362647842135918155601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (212228842053636123373449 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (9559016550244009210931760054231937945301855729980206951564874214037849 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (62947771495840902125196892804335484951500625 : Int) * (7933963164512481030025 : Int) * (9559016550244009210931760054231937945301855729980206951564874214037849 : Int) = (499425300336150435439808344281500512233577645386580427469431265625 : Int) * 45041081399427228708709263362647842135918155601 * 212228842053636123373449 := by decide +kernel
  have hBridge15 : (q11EdgeS005G002082P00LogP2 * (q11EdgeS005G002082P00LogY ^ 2)) = N3.frac (499425300336150435439808344281500512233577645386580427469431265625) (9559016550244009210931760054231937945301855729980206951564874214037849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9559016550244009210931760054231937945301855729980206951564874214037849 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (9559016550244009210931760054231937945301855729980206951564874214037849 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (499425300336150435439808344281500512233577645386580427469431265625 : Int) * 9559016550244009210931760054231937945301855729980206951564874214037849 = (499425300336150435439808344281500512233577645386580427469431265625 : Int) * 9559016550244009210931760054231937945301855729980206951564874214037849 := by decide +kernel
  have hBridge19 : (q11EdgeS005G002082P00LogP2 * (q11EdgeS005G002082P00LogY ^ 2)) = q11EdgeS005G002082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082P00LogY ^ 2) 2 q11EdgeS005G002082P00LogP2 q11EdgeS005G002082P00LogP3 q11EdgeS005G002082P00LogP2_exact hBridge19
theorem q11EdgeS005G002082P00LogP4_exact : (q11EdgeS005G002082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G002082P00LogP4 := by
  have hBridge1 : q11EdgeS005G002082P00LogP4 = N3.frac (3962421936292600364678814896646800354874309603493012636564370324280688376708439375390625) (2028699013629829483291109707054245212235797936680204604047469230445879779119471105977647671201) := by simp only [q11EdgeS005G002082P00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G002082P00LogP3 = N3.frac (499425300336150435439808344281500512233577645386580427469431265625) (9559016550244009210931760054231937945301855729980206951564874214037849) := by simp only [q11EdgeS005G002082P00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G002082P00LogY = N3.frac (-89072796995) (460683016893) := by simp only [q11EdgeS005G002082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (460683016893 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (460683016893 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (212228842053636123373449 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-89072796995 : Int) * (-89072796995 : Int) * (212228842053636123373449 : Int) = (7933963164512481030025 : Int) * 460683016893 * 460683016893 := by decide +kernel
  have hBridge8 : (q11EdgeS005G002082P00LogY * q11EdgeS005G002082P00LogY) = N3.frac (7933963164512481030025) (212228842053636123373449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082P00LogY ^ 2) = (q11EdgeS005G002082P00LogY * q11EdgeS005G002082P00LogY) := pow_two q11EdgeS005G002082P00LogY
  have hBridge10 : (q11EdgeS005G002082P00LogY ^ 2) = N3.frac (7933963164512481030025) (212228842053636123373449) := hBridge9.trans hBridge8
  have hInt11 : (9559016550244009210931760054231937945301855729980206951564874214037849 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (212228842053636123373449 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2028699013629829483291109707054245212235797936680204604047469230445879779119471105977647671201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (499425300336150435439808344281500512233577645386580427469431265625 : Int) * (7933963164512481030025 : Int) * (2028699013629829483291109707054245212235797936680204604047469230445879779119471105977647671201 : Int) = (3962421936292600364678814896646800354874309603493012636564370324280688376708439375390625 : Int) * 9559016550244009210931760054231937945301855729980206951564874214037849 * 212228842053636123373449 := by decide +kernel
  have hBridge15 : (q11EdgeS005G002082P00LogP3 * (q11EdgeS005G002082P00LogY ^ 2)) = N3.frac (3962421936292600364678814896646800354874309603493012636564370324280688376708439375390625) (2028699013629829483291109707054245212235797936680204604047469230445879779119471105977647671201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2028699013629829483291109707054245212235797936680204604047469230445879779119471105977647671201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2028699013629829483291109707054245212235797936680204604047469230445879779119471105977647671201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3962421936292600364678814896646800354874309603493012636564370324280688376708439375390625 : Int) * 2028699013629829483291109707054245212235797936680204604047469230445879779119471105977647671201 = (3962421936292600364678814896646800354874309603493012636564370324280688376708439375390625 : Int) * 2028699013629829483291109707054245212235797936680204604047469230445879779119471105977647671201 := by decide +kernel
  have hBridge19 : (q11EdgeS005G002082P00LogP3 * (q11EdgeS005G002082P00LogY ^ 2)) = q11EdgeS005G002082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082P00LogY ^ 2) 3 q11EdgeS005G002082P00LogP3 q11EdgeS005G002082P00LogP4 q11EdgeS005G002082P00LogP3_exact hBridge19
theorem q11EdgeS005G002082P00LogP5_exact : (q11EdgeS005G002082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G002082P00LogP5 := by
  have hBridge1 : q11EdgeS005G002082P00LogP5 = N3.frac (31437709684801712094439570845846470820564766408531529704897082121574565858370624018787973091147955136728515625) (430548442538012478478974390598956288336484719912970330839235077271302295853575021790943584710535490041446938885342249) := by simp only [q11EdgeS005G002082P00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G002082P00LogP4 = N3.frac (3962421936292600364678814896646800354874309603493012636564370324280688376708439375390625) (2028699013629829483291109707054245212235797936680204604047469230445879779119471105977647671201) := by simp only [q11EdgeS005G002082P00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G002082P00LogY = N3.frac (-89072796995) (460683016893) := by simp only [q11EdgeS005G002082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (460683016893 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (460683016893 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (212228842053636123373449 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-89072796995 : Int) * (-89072796995 : Int) * (212228842053636123373449 : Int) = (7933963164512481030025 : Int) * 460683016893 * 460683016893 := by decide +kernel
  have hBridge8 : (q11EdgeS005G002082P00LogY * q11EdgeS005G002082P00LogY) = N3.frac (7933963164512481030025) (212228842053636123373449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082P00LogY ^ 2) = (q11EdgeS005G002082P00LogY * q11EdgeS005G002082P00LogY) := pow_two q11EdgeS005G002082P00LogY
  have hBridge10 : (q11EdgeS005G002082P00LogY ^ 2) = N3.frac (7933963164512481030025) (212228842053636123373449) := hBridge9.trans hBridge8
  have hInt11 : (2028699013629829483291109707054245212235797936680204604047469230445879779119471105977647671201 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (212228842053636123373449 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (430548442538012478478974390598956288336484719912970330839235077271302295853575021790943584710535490041446938885342249 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3962421936292600364678814896646800354874309603493012636564370324280688376708439375390625 : Int) * (7933963164512481030025 : Int) * (430548442538012478478974390598956288336484719912970330839235077271302295853575021790943584710535490041446938885342249 : Int) = (31437709684801712094439570845846470820564766408531529704897082121574565858370624018787973091147955136728515625 : Int) * 2028699013629829483291109707054245212235797936680204604047469230445879779119471105977647671201 * 212228842053636123373449 := by decide +kernel
  have hBridge15 : (q11EdgeS005G002082P00LogP4 * (q11EdgeS005G002082P00LogY ^ 2)) = N3.frac (31437709684801712094439570845846470820564766408531529704897082121574565858370624018787973091147955136728515625) (430548442538012478478974390598956288336484719912970330839235077271302295853575021790943584710535490041446938885342249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (430548442538012478478974390598956288336484719912970330839235077271302295853575021790943584710535490041446938885342249 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (430548442538012478478974390598956288336484719912970330839235077271302295853575021790943584710535490041446938885342249 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (31437709684801712094439570845846470820564766408531529704897082121574565858370624018787973091147955136728515625 : Int) * 430548442538012478478974390598956288336484719912970330839235077271302295853575021790943584710535490041446938885342249 = (31437709684801712094439570845846470820564766408531529704897082121574565858370624018787973091147955136728515625 : Int) * 430548442538012478478974390598956288336484719912970330839235077271302295853575021790943584710535490041446938885342249 := by decide +kernel
  have hBridge19 : (q11EdgeS005G002082P00LogP4 * (q11EdgeS005G002082P00LogY ^ 2)) = q11EdgeS005G002082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082P00LogY ^ 2) 4 q11EdgeS005G002082P00LogP4 q11EdgeS005G002082P00LogP5 q11EdgeS005G002082P00LogP4_exact hBridge19
theorem q11EdgeS005G002082P00LogP6_exact : (q11EdgeS005G002082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G002082P00LogP6 := by
  have hBridge1 : q11EdgeS005G002082P00LogP6 = N3.frac (249425630615854064242310943816956113231960070220687870452492998254510116131886117810697398096741555930562113695291556896289306640625) (91374797407838878671357811053083524885780428805452820842212256742091768992965203117292034013174320959800107550374047611461675644252804546801) := by simp only [q11EdgeS005G002082P00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G002082P00LogP5 = N3.frac (31437709684801712094439570845846470820564766408531529704897082121574565858370624018787973091147955136728515625) (430548442538012478478974390598956288336484719912970330839235077271302295853575021790943584710535490041446938885342249) := by simp only [q11EdgeS005G002082P00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G002082P00LogY = N3.frac (-89072796995) (460683016893) := by simp only [q11EdgeS005G002082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (460683016893 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (460683016893 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (212228842053636123373449 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-89072796995 : Int) * (-89072796995 : Int) * (212228842053636123373449 : Int) = (7933963164512481030025 : Int) * 460683016893 * 460683016893 := by decide +kernel
  have hBridge8 : (q11EdgeS005G002082P00LogY * q11EdgeS005G002082P00LogY) = N3.frac (7933963164512481030025) (212228842053636123373449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082P00LogY ^ 2) = (q11EdgeS005G002082P00LogY * q11EdgeS005G002082P00LogY) := pow_two q11EdgeS005G002082P00LogY
  have hBridge10 : (q11EdgeS005G002082P00LogY ^ 2) = N3.frac (7933963164512481030025) (212228842053636123373449) := hBridge9.trans hBridge8
  have hInt11 : (430548442538012478478974390598956288336484719912970330839235077271302295853575021790943584710535490041446938885342249 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (212228842053636123373449 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (91374797407838878671357811053083524885780428805452820842212256742091768992965203117292034013174320959800107550374047611461675644252804546801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (31437709684801712094439570845846470820564766408531529704897082121574565858370624018787973091147955136728515625 : Int) * (7933963164512481030025 : Int) * (91374797407838878671357811053083524885780428805452820842212256742091768992965203117292034013174320959800107550374047611461675644252804546801 : Int) = (249425630615854064242310943816956113231960070220687870452492998254510116131886117810697398096741555930562113695291556896289306640625 : Int) * 430548442538012478478974390598956288336484719912970330839235077271302295853575021790943584710535490041446938885342249 * 212228842053636123373449 := by decide +kernel
  have hBridge15 : (q11EdgeS005G002082P00LogP5 * (q11EdgeS005G002082P00LogY ^ 2)) = N3.frac (249425630615854064242310943816956113231960070220687870452492998254510116131886117810697398096741555930562113695291556896289306640625) (91374797407838878671357811053083524885780428805452820842212256742091768992965203117292034013174320959800107550374047611461675644252804546801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (91374797407838878671357811053083524885780428805452820842212256742091768992965203117292034013174320959800107550374047611461675644252804546801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (91374797407838878671357811053083524885780428805452820842212256742091768992965203117292034013174320959800107550374047611461675644252804546801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (249425630615854064242310943816956113231960070220687870452492998254510116131886117810697398096741555930562113695291556896289306640625 : Int) * 91374797407838878671357811053083524885780428805452820842212256742091768992965203117292034013174320959800107550374047611461675644252804546801 = (249425630615854064242310943816956113231960070220687870452492998254510116131886117810697398096741555930562113695291556896289306640625 : Int) * 91374797407838878671357811053083524885780428805452820842212256742091768992965203117292034013174320959800107550374047611461675644252804546801 := by decide +kernel
  have hBridge19 : (q11EdgeS005G002082P00LogP5 * (q11EdgeS005G002082P00LogY ^ 2)) = q11EdgeS005G002082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082P00LogY ^ 2) 5 q11EdgeS005G002082P00LogP5 q11EdgeS005G002082P00LogP6 q11EdgeS005G002082P00LogP5_exact hBridge19
def q11EdgeS005G002082P00LogPositive : QI := ⟨((546823231765 : Rat) / 549755813888), ((136705808243 : Rat) / 137438953472)⟩
theorem q11EdgeS005G002082P00LogPositive_exact : logPos q11EdgeS005G002082P00LogArgument q11EdgeS005G002082P00LogK = q11EdgeS005G002082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G002082P00LogArgument q11EdgeS005G002082P00LogK q11EdgeS005G002082P00LogDown q11EdgeS005G002082P00LogUp q11EdgeS005G002082P00LogY q11EdgeS005G002082P00LogH0 q11EdgeS005G002082P00LogP6 q11EdgeS005G002082P00LogPositive
    q11EdgeS005G002082P00LogDown_exact q11EdgeS005G002082P00LogUp_exact q11EdgeS005G002082P00LogY_exact q11EdgeS005G002082P00LogH0_exact q11EdgeS005G002082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G002082P00LogDown = N3.frac (185805109949) (274877906944) := by simp only [q11EdgeS005G002082P00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G002082P00LogUp = N3.frac (743220439797) (1099511627776) := by simp only [q11EdgeS005G002082P00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G002082P00LogY = N3.frac (-89072796995) (460683016893) := by simp only [q11EdgeS005G002082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G002082P00LogH0 = N3.frac (4796410342488572140598046521688277469791858392732317183407792655724011905312959893067640140074329734273595967726576164) (4736032867918137263268718296588519171701331919042673639231585849984325254389325239700379431815890390455916327738764739) := by simp only [q11EdgeS005G002082P00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G002082P00LogP6 = N3.frac (249425630615854064242310943816956113231960070220687870452492998254510116131886117810697398096741555930562113695291556896289306640625) (91374797407838878671357811053083524885780428805452820842212256742091768992965203117292034013174320959800107550374047611461675644252804546801) := by simp only [q11EdgeS005G002082P00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 274877906944 < (185805109949 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G002082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (460683016893 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-89072796995 : Int) * 1 < (0 : Int) * 460683016893 := by decide +kernel
  have hBridge16 : q11EdgeS005G002082P00LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G002082P00LogY) = N3.frac (89072796995) (460683016893) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-89072796995) (460683016893))
  have hInt18 : (460683016893 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4736032867918137263268718296588519171701331919042673639231585849984325254389325239700379431815890390455916327738764739 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2181809909696934466595515739425746961846739060010936128530010451667508674953044041799761172045749574412239267583471880747689735927 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-89072796995 : Int) * (4796410342488572140598046521688277469791858392732317183407792655724011905312959893067640140074329734273595967726576164 : Int) * (2181809909696934466595515739425746961846739060010936128530010451667508674953044041799761172045749574412239267583471880747689735927 : Int) = (-427229684741203009386902395719905803738002447519632671853632497524356837188904438497790818000554136631644307421959890322377827180 : Int) * 460683016893 * 4736032867918137263268718296588519171701331919042673639231585849984325254389325239700379431815890390455916327738764739 := by decide +kernel
  have hBridge22 : (q11EdgeS005G002082P00LogY * q11EdgeS005G002082P00LogH0) = N3.frac (-427229684741203009386902395719905803738002447519632671853632497524356837188904438497790818000554136631644307421959890322377827180) (2181809909696934466595515739425746961846739060010936128530010451667508674953044041799761172045749574412239267583471880747689735927) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2181809909696934466595515739425746961846739060010936128530010451667508674953044041799761172045749574412239267583471880747689735927 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2181809909696934466595515739425746961846739060010936128530010451667508674953044041799761172045749574412239267583471880747689735927 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-427229684741203009386902395719905803738002447519632671853632497524356837188904438497790818000554136631644307421959890322377827180 : Int) * (2181809909696934466595515739425746961846739060010936128530010451667508674953044041799761172045749574412239267583471880747689735927 : Int) = (-854459369482406018773804791439811607476004895039265343707264995048713674377808876995581636001108273263288614843919780644755654360 : Int) * 1 * 2181809909696934466595515739425746961846739060010936128530010451667508674953044041799761172045749574412239267583471880747689735927 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G002082P00LogY * q11EdgeS005G002082P00LogH0)) = N3.frac (-854459369482406018773804791439811607476004895039265343707264995048713674377808876995581636001108273263288614843919780644755654360) (2181809909696934466595515739425746961846739060010936128530010451667508674953044041799761172045749574412239267583471880747689735927) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (460683016893 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (91374797407838878671357811053083524885780428805452820842212256742091768992965203117292034013174320959800107550374047611461675644252804546801 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (42094817337829890753579307864615179614695971178871205674567371560208715559142442265844622365705516287277396920532184224259785421243401415396552292109293 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (89072796995 : Int) * (249425630615854064242310943816956113231960070220687870452492998254510116131886117810697398096741555930562113695291556896289306640625 : Int) * (42094817337829890753579307864615179614695971178871205674567371560208715559142442265844622365705516287277396920532184224259785421243401415396552292109293 : Int) = (22217038561195825892801051188274582312734612680713275534073767625182868917389366818210903180045759982383397469418814134760669679189696044921875 : Int) * 460683016893 * 91374797407838878671357811053083524885780428805452820842212256742091768992965203117292034013174320959800107550374047611461675644252804546801 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G002082P00LogY) * q11EdgeS005G002082P00LogP6) = N3.frac (22217038561195825892801051188274582312734612680713275534073767625182868917389366818210903180045759982383397469418814134760669679189696044921875) (42094817337829890753579307864615179614695971178871205674567371560208715559142442265844622365705516287277396920532184224259785421243401415396552292109293) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (460683016893 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (460683016893 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (212228842053636123373449 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-89072796995 : Int) * (-89072796995 : Int) * (212228842053636123373449 : Int) = (7933963164512481030025 : Int) * 460683016893 * 460683016893 := by decide +kernel
  have hBridge37 : (q11EdgeS005G002082P00LogY * q11EdgeS005G002082P00LogY) = N3.frac (7933963164512481030025) (212228842053636123373449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G002082P00LogY ^ 2) = (q11EdgeS005G002082P00LogY * q11EdgeS005G002082P00LogY) := pow_two q11EdgeS005G002082P00LogY
  have hBridge39 : (q11EdgeS005G002082P00LogY ^ 2) = N3.frac (7933963164512481030025) (212228842053636123373449) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (212228842053636123373449 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (212228842053636123373449 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 212228842053636123373449 - (7933963164512481030025 : Int) * 1) * (212228842053636123373449 : Int) = (204294878889123642343424 : Int) * 1 * 212228842053636123373449 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G002082P00LogY ^ 2)) = N3.frac (204294878889123642343424) (212228842053636123373449) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (42094817337829890753579307864615179614695971178871205674567371560208715559142442265844622365705516287277396920532184224259785421243401415396552292109293 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (212228842053636123373449 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (40521144660056819785258303539595916635635612322447661684515037266847028127494943976583300517336500432149725077070402864177976293510955470302462364090368 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (204294878889123642343424 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (22217038561195825892801051188274582312734612680713275534073767625182868917389366818210903180045759982383397469418814134760669679189696044921875 : Int) * 212228842053636123373449 * (40521144660056819785258303539595916635635612322447661684515037266847028127494943976583300517336500432149725077070402864177976293510955470302462364090368 : Int) = (22217038561195825892801051188274582312734612680713275534073767625182868917389366818210903180045759982383397469418814134760669679189696044921875 : Int) * 42094817337829890753579307864615179614695971178871205674567371560208715559142442265844622365705516287277396920532184224259785421243401415396552292109293 * (204294878889123642343424 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G002082P00LogY) * q11EdgeS005G002082P00LogP6) / ((1 : Rat) - (q11EdgeS005G002082P00LogY ^ 2))) = N3.frac (22217038561195825892801051188274582312734612680713275534073767625182868917389366818210903180045759982383397469418814134760669679189696044921875) (40521144660056819785258303539595916635635612322447661684515037266847028127494943976583300517336500432149725077070402864177976293510955470302462364090368) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (40521144660056819785258303539595916635635612322447661684515037266847028127494943976583300517336500432149725077070402864177976293510955470302462364090368 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (20260572330028409892629151769797958317817806161223830842257518633423514063747471988291650258668250216074862538535201432088988146755477735151231182045184 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (22217038561195825892801051188274582312734612680713275534073767625182868917389366818210903180045759982383397469418814134760669679189696044921875 : Int) * (20260572330028409892629151769797958317817806161223830842257518633423514063747471988291650258668250216074862538535201432088988146755477735151231182045184 : Int) = (22217038561195825892801051188274582312734612680713275534073767625182868917389366818210903180045759982383397469418814134760669679189696044921875 : Int) * 1 * 40521144660056819785258303539595916635635612322447661684515037266847028127494943976583300517336500432149725077070402864177976293510955470302462364090368 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G002082P00LogY) * q11EdgeS005G002082P00LogP6) / ((1 : Rat) - (q11EdgeS005G002082P00LogY ^ 2)))) = N3.frac (22217038561195825892801051188274582312734612680713275534073767625182868917389366818210903180045759982383397469418814134760669679189696044921875) (20260572330028409892629151769797958317817806161223830842257518633423514063747471988291650258668250216074862538535201432088988146755477735151231182045184) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS005G002082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS005G002082P00LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS005G002082P00LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G002082P00LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((743220439797 : Int) * 274877906944 - (185805109949 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge71 : (q11EdgeS005G002082P00LogUp - q11EdgeS005G002082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (743220439796 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (185805109949 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 274877906944 * (743220439796 : Int) = (1 : Int) * 1099511627776 * (185805109949 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G002082P00LogUp - q11EdgeS005G002082P00LogDown) / q11EdgeS005G002082P00LogDown) = N3.frac (1) (743220439796) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (2181809909696934466595515739425746961846739060010936128530010451667508674953044041799761172045749574412239267583471880747689735927 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (20260572330028409892629151769797958317817806161223830842257518633423514063747471988291650258668250216074862538535201432088988146755477735151231182045184 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (222866295630312508818920669467777541495995867773462139264832704967658654701222191871208152845350752376823487923887215752978869614310255086663543002497024 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-854459369482406018773804791439811607476004895039265343707264995048713674377808876995581636001108273263288614843919780644755654360 : Int) * 20260572330028409892629151769797958317817806161223830842257518633423514063747471988291650258668250216074862538535201432088988146755477735151231182045184 - (22217038561195825892801051188274582312734612680713275534073767625182868917389366818210903180045759982383397469418814134760669679189696044921875 : Int) * 2181809909696934466595515739425746961846739060010936128530010451667508674953044041799761172045749574412239267583471880747689735927) * (222866295630312508818920669467777541495995867773462139264832704967658654701222191871208152845350752376823487923887215752978869614310255086663543002497024 : Int) = (-87280836946429967963415338972323188893862987883988379475487336051060173786058674926652192235146445197537630391496665360076937449442831687487128975604945 : Int) * 2181809909696934466595515739425746961846739060010936128530010451667508674953044041799761172045749574412239267583471880747689735927 * 20260572330028409892629151769797958317817806161223830842257518633423514063747471988291650258668250216074862538535201432088988146755477735151231182045184 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G002082P00LogY * q11EdgeS005G002082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G002082P00LogY) * q11EdgeS005G002082P00LogP6) / ((1 : Rat) - (q11EdgeS005G002082P00LogY ^ 2))))) = N3.frac (-87280836946429967963415338972323188893862987883988379475487336051060173786058674926652192235146445197537630391496665360076937449442831687487128975604945) (222866295630312508818920669467777541495995867773462139264832704967658654701222191871208152845350752376823487923887215752978869614310255086663543002497024) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G002082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (222866295630312508818920669467777541495995867773462139264832704967658654701222191871208152845350752376823487923887215752978869614310255086663543002497024 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (106270931067615751656971297010315676448820051085215634949127533420399978018389793334583355353045822323238128625815971256722864920764091056186458112000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-87280836946429967963415338972323188893862987883988379475487336051060173786058674926652192235146445197537630391496665360076937449442831687487128975604945 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 222866295630312508818920669467777541495995867773462139264832704967658654701222191871208152845350752376823487923887215752978869614310255086663543002497024) * (106270931067615751656971297010315676448820051085215634949127533420399978018389793334583355353045822323238128625815971256722864920764091056186458112000000000000000000000 : Int) = (105704046234870329752147918695599160001242163926251348664671965624385828691075578470549183021146029358585013204567262346577264135587515735917836369252289181422234828283 : Int) * 222866295630312508818920669467777541495995867773462139264832704967658654701222191871208152845350752376823487923887215752978869614310255086663543002497024 * 500000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G002082P00LogY * q11EdgeS005G002082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G002082P00LogY) * q11EdgeS005G002082P00LogP6) / ((1 : Rat) - (q11EdgeS005G002082P00LogY ^ 2))))) + ((q11EdgeS005G002082P00LogK : Rat) * L2.lo)) = N3.frac (105704046234870329752147918695599160001242163926251348664671965624385828691075578470549183021146029358585013204567262346577264135587515735917836369252289181422234828283) (106270931067615751656971297010315676448820051085215634949127533420399978018389793334583355353045822323238128625815971256722864920764091056186458112000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (2181809909696934466595515739425746961846739060010936128530010451667508674953044041799761172045749574412239267583471880747689735927 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (20260572330028409892629151769797958317817806161223830842257518633423514063747471988291650258668250216074862538535201432088988146755477735151231182045184 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (74288765210104169606306889822592513831998622591154046421610901655886218233740730623736050948450250792274495974629071917659623204770085028887847667499008 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-854459369482406018773804791439811607476004895039265343707264995048713674377808876995581636001108273263288614843919780644755654360 : Int) * 20260572330028409892629151769797958317817806161223830842257518633423514063747471988291650258668250216074862538535201432088988146755477735151231182045184 + (22217038561195825892801051188274582312734612680713275534073767625182868917389366818210903180045759982383397469418814134760669679189696044921875 : Int) * 2181809909696934466595515739425746961846739060010936128530010451667508674953044041799761172045749574412239267583471880747689735927) * (74288765210104169606306889822592513831998622591154046421610901655886218233740730623736050948450250792274495974629071917659623204770085028887847667499008 : Int) = (-29093612152551706539035723110233354250607392334608966833265091433812428677345186248028707411502191745510303593020640344287675494902699581771271995774565 : Int) * 2181809909696934466595515739425746961846739060010936128530010451667508674953044041799761172045749574412239267583471880747689735927 * 20260572330028409892629151769797958317817806161223830842257518633423514063747471988291650258668250216074862538535201432088988146755477735151231182045184 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G002082P00LogY * q11EdgeS005G002082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G002082P00LogY) * q11EdgeS005G002082P00LogP6) / ((1 : Rat) - (q11EdgeS005G002082P00LogY ^ 2))))) = N3.frac (-29093612152551706539035723110233354250607392334608966833265091433812428677345186248028707411502191745510303593020640344287675494902699581771271995774565) (74288765210104169606306889822592513831998622591154046421610901655886218233740730623736050948450250792274495974629071917659623204770085028887847667499008) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (74288765210104169606306889822592513831998622591154046421610901655886218233740730623736050948450250792274495974629071917659623204770085028887847667499008 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (743220439796 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (74288765210104169606306889822592513831998622591154046421610901655886218233740730623736050948450250792274495974629071917659623204770085028887847667499008 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-29093612152551706539035723110233354250607392334608966833265091433812428677345186248028707411502191745510303593020640344287675494902699581771271995774565 : Int) * 743220439796 + (1 : Int) * 74288765210104169606306889822592513831998622591154046421610901655886218233740730623736050948450250792274495974629071917659623204770085028887847667499008) * (74288765210104169606306889822592513831998622591154046421610901655886218233740730623736050948450250792274495974629071917659623204770085028887847667499008 : Int) = (-29093612152451751315481194610974869508622466030379600390310502078352362037937718104831698147553630345888467605416304492806096778337932227708751022511717 : Int) * 74288765210104169606306889822592513831998622591154046421610901655886218233740730623736050948450250792274495974629071917659623204770085028887847667499008 * 743220439796 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G002082P00LogY * q11EdgeS005G002082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G002082P00LogY) * q11EdgeS005G002082P00LogP6) / ((1 : Rat) - (q11EdgeS005G002082P00LogY ^ 2))))) + ((q11EdgeS005G002082P00LogUp - q11EdgeS005G002082P00LogDown) / q11EdgeS005G002082P00LogDown)) = N3.frac (-29093612152451751315481194610974869508622466030379600390310502078352362037937718104831698147553630345888467605416304492806096778337932227708751022511717) (74288765210104169606306889822592513831998622591154046421610901655886218233740730623736050948450250792274495974629071917659623204770085028887847667499008) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G002082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (74288765210104169606306889822592513831998622591154046421610901655886218233740730623736050948450250792274495974629071917659623204770085028887847667499008 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (35423643689205250552323765670105225482940017028405211649709177806799992672796597778194451784348607441079376208605323752240954973588030352062152704000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-29093612152451751315481194610974869508622466030379600390310502078352362037937718104831698147553630345888467605416304492806096778337932227708751022511717 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 74288765210104169606306889822592513831998622591154046421610901655886218233740730623736050948450250792274495974629071917659623204770085028887847667499008) * (35423643689205250552323765670105225482940017028405211649709177806799992672796597778194451784348607441079376208605323752240954973588030352062152704000000000000000000000 : Int) = (35234682156026442177739779109791497386385351450292428611495012220487912712402616749248755037474701612000452914702589790195067203323434072570545836249763372988912216919 : Int) * 74288765210104169606306889822592513831998622591154046421610901655886218233740730623736050948450250792274495974629071917659623204770085028887847667499008 * 250000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G002082P00LogY * q11EdgeS005G002082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G002082P00LogY) * q11EdgeS005G002082P00LogP6) / ((1 : Rat) - (q11EdgeS005G002082P00LogY ^ 2))))) + ((q11EdgeS005G002082P00LogUp - q11EdgeS005G002082P00LogDown) / q11EdgeS005G002082P00LogDown)) + ((q11EdgeS005G002082P00LogK : Rat) * L2.hi)) = N3.frac (35234682156026442177739779109791497386385351450292428611495012220487912712402616749248755037474701612000452914702589790195067203323434072570545836249763372988912216919) (35423643689205250552323765670105225482940017028405211649709177806799992672796597778194451784348607441079376208605323752240954973588030352062152704000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (106270931067615751656971297010315676448820051085215634949127533420399978018389793334583355353045822323238128625815971256722864920764091056186458112000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (1093646463530 : Int) * 106270931067615751656971297010315676448820051085215634949127533420399978018389793334583355353045822323238128625815971256722864920764091056186458112000000000000000000000 ≤ (105704046234870329752147918695599160001242163926251348664671965624385828691075578470549183021146029358585013204567262346577264135587515735917836369252289181422234828283 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (105704046234870329752147918695599160001242163926251348664671965624385828691075578470549183021146029358585013204567262346577264135587515735917836369252289181422234828283 : Int) * 1099511627776 < ((1093646463530 : Int)+1) * 106270931067615751656971297010315676448820051085215634949127533420399978018389793334583355353045822323238128625815971256722864920764091056186458112000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G002082P00LogY * q11EdgeS005G002082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G002082P00LogY) * q11EdgeS005G002082P00LogP6) / ((1 : Rat) - (q11EdgeS005G002082P00LogY ^ 2))))) + ((q11EdgeS005G002082P00LogK : Rat) * L2.lo))) = N3.frac (1093646463530) 1099511627776 := root129_rdn_cert (1093646463530 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (35423643689205250552323765670105225482940017028405211649709177806799992672796597778194451784348607441079376208605323752240954973588030352062152704000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((1093646465944 : Int)-1) * 35423643689205250552323765670105225482940017028405211649709177806799992672796597778194451784348607441079376208605323752240954973588030352062152704000000000000000000000 < (35234682156026442177739779109791497386385351450292428611495012220487912712402616749248755037474701612000452914702589790195067203323434072570545836249763372988912216919 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (35234682156026442177739779109791497386385351450292428611495012220487912712402616749248755037474701612000452914702589790195067203323434072570545836249763372988912216919 : Int) * 1099511627776 ≤ (1093646465944 : Int) * 35423643689205250552323765670105225482940017028405211649709177806799992672796597778194451784348607441079376208605323752240954973588030352062152704000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G002082P00LogY * q11EdgeS005G002082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G002082P00LogY) * q11EdgeS005G002082P00LogP6) / ((1 : Rat) - (q11EdgeS005G002082P00LogY ^ 2))))) + ((q11EdgeS005G002082P00LogUp - q11EdgeS005G002082P00LogDown) / q11EdgeS005G002082P00LogDown)) + ((q11EdgeS005G002082P00LogK : Rat) * L2.hi))) = N3.frac (1093646465944) 1099511627776 := root129_rup_cert (1093646465944 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G002082P00LogPositive.lo = N3.frac (546823231765) (549755813888) := by simp only [q11EdgeS005G002082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G002082P00LogPositive.hi = N3.frac (136705808243) (137438953472) := by simp only [q11EdgeS005G002082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (1093646463530 : Int) * 549755813888 = (546823231765 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G002082P00LogY * q11EdgeS005G002082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G002082P00LogY) * q11EdgeS005G002082P00LogP6) / ((1 : Rat) - (q11EdgeS005G002082P00LogY ^ 2))))) + ((q11EdgeS005G002082P00LogK : Rat) * L2.lo))) = q11EdgeS005G002082P00LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (1093646465944 : Int) * 137438953472 = (136705808243 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G002082P00LogY * q11EdgeS005G002082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G002082P00LogY) * q11EdgeS005G002082P00LogP6) / ((1 : Rat) - (q11EdgeS005G002082P00LogY ^ 2))))) + ((q11EdgeS005G002082P00LogUp - q11EdgeS005G002082P00LogDown) / q11EdgeS005G002082P00LogDown)) + ((q11EdgeS005G002082P00LogK : Rat) * L2.hi))) = q11EdgeS005G002082P00LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G002082P00LogValue : QI := ⟨((546823231765 : Rat) / 549755813888), ((136705808243 : Rat) / 137438953472)⟩
theorem q11EdgeS005G002082P00LogValue_exact : logI q11EdgeS005G002082P00LogArgument = q11EdgeS005G002082P00LogValue := by
  refine q11LogI082_exact q11EdgeS005G002082P00LogArgument q11EdgeS005G002082P00LogK q11EdgeS005G002082P00LogPositive q11EdgeS005G002082P00LogValue q11EdgeS005G002082P00LogK_exact q11EdgeS005G002082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G002082P00LogArgument = N3.frac (658235885573715269114537712283876754589441) (243446618006775326481245492220636025000000) := by simp only [q11EdgeS005G002082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (243446618006775326481245492220636025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 243446618006775326481245492220636025000000 < (658235885573715269114537712283876754589441 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G002082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G002082P00LogPositive.lo = N3.frac (546823231765) (549755813888) := by simp only [q11EdgeS005G002082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G002082P00LogPositive.hi = N3.frac (136705808243) (137438953472) := by simp only [q11EdgeS005G002082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G002082P00LogValue.lo = N3.frac (546823231765) (549755813888) := by simp only [q11EdgeS005G002082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G002082P00LogValue.hi = N3.frac (136705808243) (137438953472) := by simp only [q11EdgeS005G002082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (546823231765 : Int) * 549755813888 = (546823231765 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G002082P00LogPositive.lo = q11EdgeS005G002082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (136705808243 : Int) * 137438953472 = (136705808243 : Int) * 137438953472 := by decide +kernel
  have hBridge20 : q11EdgeS005G002082P00LogPositive.hi = q11EdgeS005G002082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G002082P00AtanMagnitude : Rat := ((66830842202127157831 : Rat) / 60497995737500000000)
def q11EdgeS005G002082P00AtanReduced : Rat := ((60497995737500000000 : Rat) / 66830842202127157831)
def q11EdgeS005G002082P00AtanRatio : Rat := ((41499456343618526507 : Rat) / 448817356021008631324)
def q11EdgeS005G002082P00AtanDown : Rat := ((101665263573 : Rat) / 1099511627776)
def q11EdgeS005G002082P00AtanUp : Rat := ((50832631787 : Rat) / 549755813888)
def q11EdgeS005G002082P00AtanIndex : Nat := 3
theorem q11EdgeS005G002082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G002082P00AtanArgument = q11EdgeS005G002082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS005G002082P00AtanArgument = N3.frac (66830842202127157831) (60497995737500000000) := by simp only [q11EdgeS005G002082P00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (60497995737500000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 60497995737500000000 ≤ (66830842202127157831 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G002082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G002082P00AtanMagnitude = N3.frac (66830842202127157831) (60497995737500000000) := by simp only [q11EdgeS005G002082P00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (60497995737500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (60497995737500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (66830842202127157831 : Int) * 60497995737500000000 = (66830842202127157831 : Int) * 60497995737500000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G002082P00AtanArgument = q11EdgeS005G002082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G002082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS005G002082P00AtanMagnitude = q11EdgeS005G002082P00AtanReduced := by
  have hBridge1 : q11EdgeS005G002082P00AtanMagnitude = N3.frac (66830842202127157831) (60497995737500000000) := by simp only [q11EdgeS005G002082P00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (60497995737500000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 60497995737500000000 < (66830842202127157831 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G002082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (60497995737500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (66830842202127157831 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (66830842202127157831 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 60497995737500000000 * (66830842202127157831 : Int) = (60497995737500000000 : Int) * 1 * (66830842202127157831 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G002082P00AtanMagnitude) = N3.frac (60497995737500000000) (66830842202127157831) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G002082P00AtanReduced = N3.frac (60497995737500000000) (66830842202127157831) := by simp only [q11EdgeS005G002082P00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (66830842202127157831 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (66830842202127157831 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (60497995737500000000 : Int) * 66830842202127157831 = (60497995737500000000 : Int) * 66830842202127157831 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G002082P00AtanMagnitude) = q11EdgeS005G002082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G002082P00AtanIndex_exact : atIdx q11EdgeS005G002082P00AtanReduced = q11EdgeS005G002082P00AtanIndex := by
  have hBridge1 : q11EdgeS005G002082P00AtanReduced = N3.frac (60497995737500000000) (66830842202127157831) := by simp only [q11EdgeS005G002082P00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (66830842202127157831 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 66830842202127157831 ≤ (60497995737500000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G002082P00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (66830842202127157831 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 66830842202127157831 ≤ (60497995737500000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G002082P00AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (66830842202127157831 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 66830842202127157831 ≤ (60497995737500000000 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G002082P00AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G002082P00AtanIndex]
theorem q11EdgeS005G002082P00AtanRatio_exact : (q11EdgeS005G002082P00AtanReduced - (q11EdgeS005G002082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS005G002082P00AtanReduced * ((q11EdgeS005G002082P00AtanIndex : Rat) / 4)) = q11EdgeS005G002082P00AtanRatio := by
  have hBridge1 : q11EdgeS005G002082P00AtanReduced = N3.frac (60497995737500000000) (66830842202127157831) := by simp only [q11EdgeS005G002082P00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G002082P00AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G002082P00AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G002082P00AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G002082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (66830842202127157831 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (267323368808508631324 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((60497995737500000000 : Int) * 4 - (3 : Int) * 66830842202127157831) * (267323368808508631324 : Int) = (41499456343618526507 : Int) * 66830842202127157831 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G002082P00AtanReduced - ((q11EdgeS005G002082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (41499456343618526507) (267323368808508631324) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (66830842202127157831 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (66830842202127157831 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (60497995737500000000 : Int) * (3 : Int) * (66830842202127157831 : Int) = (45373496803125000000 : Int) * 66830842202127157831 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G002082P00AtanReduced * ((q11EdgeS005G002082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (45373496803125000000) (66830842202127157831) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (66830842202127157831 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (66830842202127157831 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 66830842202127157831 + (45373496803125000000 : Int) * 1) * (66830842202127157831 : Int) = (112204339005252157831 : Int) * 1 * 66830842202127157831 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G002082P00AtanReduced * ((q11EdgeS005G002082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (112204339005252157831) (66830842202127157831) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (267323368808508631324 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (66830842202127157831 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (448817356021008631324 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (112204339005252157831 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (41499456343618526507 : Int) * 66830842202127157831 * (448817356021008631324 : Int) = (41499456343618526507 : Int) * 267323368808508631324 * (112204339005252157831 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G002082P00AtanReduced - ((q11EdgeS005G002082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G002082P00AtanReduced * ((q11EdgeS005G002082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (41499456343618526507) (448817356021008631324) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G002082P00AtanRatio = N3.frac (41499456343618526507) (448817356021008631324) := by simp only [q11EdgeS005G002082P00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (448817356021008631324 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (448817356021008631324 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (41499456343618526507 : Int) * 448817356021008631324 = (41499456343618526507 : Int) * 448817356021008631324 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G002082P00AtanReduced - ((q11EdgeS005G002082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G002082P00AtanReduced * ((q11EdgeS005G002082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G002082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G002082P00AtanDown_exact : rdn q11EdgeS005G002082P00AtanRatio = q11EdgeS005G002082P00AtanDown := by
  have hBridge1 : q11EdgeS005G002082P00AtanRatio = N3.frac (41499456343618526507) (448817356021008631324) := by simp only [q11EdgeS005G002082P00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (448817356021008631324 : Nat) := by decide +kernel
  have hInt3 : (101665263573 : Int) * 448817356021008631324 ≤ (41499456343618526507 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (41499456343618526507 : Int) * 1099511627776 < ((101665263573 : Int)+1) * 448817356021008631324 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G002082P00AtanRatio) = N3.frac (101665263573) 1099511627776 := root129_rdn_cert (101665263573 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G002082P00AtanDown = N3.frac (101665263573) (1099511627776) := by simp only [q11EdgeS005G002082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (101665263573 : Int) * 1099511627776 = (101665263573 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G002082P00AtanRatio) = q11EdgeS005G002082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G002082P00AtanUp_exact : rup q11EdgeS005G002082P00AtanRatio = q11EdgeS005G002082P00AtanUp := by
  have hBridge1 : q11EdgeS005G002082P00AtanRatio = N3.frac (41499456343618526507) (448817356021008631324) := by simp only [q11EdgeS005G002082P00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (448817356021008631324 : Nat) := by decide +kernel
  have hInt3 : ((101665263574 : Int)-1) * 448817356021008631324 < (41499456343618526507 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (41499456343618526507 : Int) * 1099511627776 ≤ (101665263574 : Int) * 448817356021008631324 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G002082P00AtanRatio) = N3.frac (101665263574) 1099511627776 := root129_rup_cert (101665263574 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G002082P00AtanUp = N3.frac (50832631787) (549755813888) := by simp only [q11EdgeS005G002082P00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (101665263574 : Int) * 549755813888 = (50832631787 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G002082P00AtanRatio) = q11EdgeS005G002082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G002082P00AtanH0 : Rat := ((991347409345536457525463203074764805902259013593023896345830294991871616729839413010429209712972977684656385968137497328917 : Rat) / (385 * 2 ^ 400))
def q11EdgeS005G002082P00AtanH1 : Rat := ((818162119137163494773714683070151682261701270956040545019262792581936946992940907497720437566137801 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS005G002082P00AtanH2 : Rat := ((135221889586589324147875971136539981788901423307075205736736248707817589157 : Rat) / (385 * 2 ^ 240))
def q11EdgeS005G002082P00AtanH3 : Rat := ((15970362038405060337232851334406965020596094429911 : Rat) / (77 * 2 ^ 160))
def q11EdgeS005G002082P00AtanH4 : Rat := ((13205161583404612875230975 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G002082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G002082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G002082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G002082P00AtanP1 : Rat := ((10335825817367560726329 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G002082P00AtanP2 : Rat := ((106829295326961804778148200559125502033816241 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G002082P00AtanP3 : Rat := ((1104168988691595531382491455292200054169320444198310161261676509289 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G002082P00AtanP4 : Rat := ((11412498340055223299658429126283861871432898019329650599759749154399449450899502155370081 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G002082P00AtanP5 : Rat := ((117957594983807208365408723755102229028482147265410552914556541163619232637283453455891569623793504980155562649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G002082P00AtanP6 : Rat := ((1219189155588220820462160041245502279609210897650782149995801937232814775997201186954875484427958856745999351074513766571676103285521 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G002082P00AtanH6_exact : hsum (-q11EdgeS005G002082P00AtanDown ^ 2) 6 0 = q11EdgeS005G002082P00AtanH6 := by
  have hBridge1 : q11EdgeS005G002082P00AtanDown = N3.frac (101665263573) (1099511627776) := by simp only [q11EdgeS005G002082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (101665263573 : Int) * (101665263573 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10335825817367560726329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G002082P00AtanDown * q11EdgeS005G002082P00AtanDown) = N3.frac (10335825817367560726329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P00AtanDown ^ 2) = (q11EdgeS005G002082P00AtanDown * q11EdgeS005G002082P00AtanDown) := pow_two q11EdgeS005G002082P00AtanDown
  have hBridge8 : (q11EdgeS005G002082P00AtanDown ^ 2) = N3.frac (10335825817367560726329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G002082P00AtanDown ^ 2)) = N3.frac (-10335825817367560726329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10335825817367560726329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G002082P00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G002082P00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G002082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G002082P00AtanH5_exact : hsum (-q11EdgeS005G002082P00AtanDown ^ 2) 5 1 = q11EdgeS005G002082P00AtanH5 := by
  have hBridge1 : q11EdgeS005G002082P00AtanDown = N3.frac (101665263573) (1099511627776) := by simp only [q11EdgeS005G002082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (101665263573 : Int) * (101665263573 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10335825817367560726329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G002082P00AtanDown * q11EdgeS005G002082P00AtanDown) = N3.frac (10335825817367560726329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P00AtanDown ^ 2) = (q11EdgeS005G002082P00AtanDown * q11EdgeS005G002082P00AtanDown) := pow_two q11EdgeS005G002082P00AtanDown
  have hBridge8 : (q11EdgeS005G002082P00AtanDown ^ 2) = N3.frac (10335825817367560726329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G002082P00AtanDown ^ 2)) = N3.frac (-10335825817367560726329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10335825817367560726329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G002082P00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G002082P00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G002082P00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G002082P00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-10335825817367560726329 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G002082P00AtanDown ^ 2)) * q11EdgeS005G002082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G002082P00AtanDown ^ 2)) * q11EdgeS005G002082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G002082P00AtanDown ^ 2)) * q11EdgeS005G002082P00AtanH6)) = q11EdgeS005G002082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G002082P00AtanDown ^ 2) 5 0 q11EdgeS005G002082P00AtanH6 q11EdgeS005G002082P00AtanH5 q11EdgeS005G002082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_8ad4f18229d02c9d : q11EdgeS005G002082P00AtanH4 = N3.frac (13205161583404612875230975) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G002082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082P00AtanH4_exact : hsum (-q11EdgeS005G002082P00AtanDown ^ 2) 4 2 = q11EdgeS005G002082P00AtanH4 := by
  have hBridge1 : q11EdgeS005G002082P00AtanDown = N3.frac (101665263573) (1099511627776) := by simp only [q11EdgeS005G002082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (101665263573 : Int) * (101665263573 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10335825817367560726329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G002082P00AtanDown * q11EdgeS005G002082P00AtanDown) = N3.frac (10335825817367560726329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P00AtanDown ^ 2) = (q11EdgeS005G002082P00AtanDown * q11EdgeS005G002082P00AtanDown) := pow_two q11EdgeS005G002082P00AtanDown
  have hBridge8 : (q11EdgeS005G002082P00AtanDown ^ 2) = N3.frac (10335825817367560726329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G002082P00AtanDown ^ 2)) = N3.frac (-10335825817367560726329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10335825817367560726329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G002082P00AtanH4 = N3.frac (13205161583404612875230975) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8ad4f18229d02c9d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G002082P00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G002082P00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-10335825817367560726329 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-10335825817367560726329 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G002082P00AtanDown ^ 2)) * q11EdgeS005G002082P00AtanH5) = N3.frac (-10335825817367560726329) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-10335825817367560726329 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13205161583404612875230975 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G002082P00AtanDown ^ 2)) * q11EdgeS005G002082P00AtanH5)) = N3.frac (13205161583404612875230975) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13205161583404612875230975 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13205161583404612875230975 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G002082P00AtanDown ^ 2)) * q11EdgeS005G002082P00AtanH5)) = q11EdgeS005G002082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G002082P00AtanDown ^ 2) 4 1 q11EdgeS005G002082P00AtanH5 q11EdgeS005G002082P00AtanH4 q11EdgeS005G002082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_eb1efbd690b0b79d : q11EdgeS005G002082P00AtanH3 = N3.frac (15970362038405060337232851334406965020596094429911) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G002082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082P00AtanH3_exact : hsum (-q11EdgeS005G002082P00AtanDown ^ 2) 3 3 = q11EdgeS005G002082P00AtanH3 := by
  have hBridge1 : q11EdgeS005G002082P00AtanDown = N3.frac (101665263573) (1099511627776) := by simp only [q11EdgeS005G002082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (101665263573 : Int) * (101665263573 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10335825817367560726329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G002082P00AtanDown * q11EdgeS005G002082P00AtanDown) = N3.frac (10335825817367560726329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P00AtanDown ^ 2) = (q11EdgeS005G002082P00AtanDown * q11EdgeS005G002082P00AtanDown) := pow_two q11EdgeS005G002082P00AtanDown
  have hBridge8 : (q11EdgeS005G002082P00AtanDown ^ 2) = N3.frac (10335825817367560726329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G002082P00AtanDown ^ 2)) = N3.frac (-10335825817367560726329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10335825817367560726329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G002082P00AtanH3 = N3.frac (15970362038405060337232851334406965020596094429911) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_eb1efbd690b0b79d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G002082P00AtanH4 = N3.frac (13205161583404612875230975) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8ad4f18229d02c9d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-10335825817367560726329 : Int) * (13205161583404612875230975 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-15165138890695966143954546496021170802737648975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G002082P00AtanDown ^ 2)) * q11EdgeS005G002082P00AtanH4) = N3.frac (-15165138890695966143954546496021170802737648975) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-15165138890695966143954546496021170802737648975 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15970362038405060337232851334406965020596094429911 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G002082P00AtanDown ^ 2)) * q11EdgeS005G002082P00AtanH4)) = N3.frac (15970362038405060337232851334406965020596094429911) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15970362038405060337232851334406965020596094429911 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15970362038405060337232851334406965020596094429911 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G002082P00AtanDown ^ 2)) * q11EdgeS005G002082P00AtanH4)) = q11EdgeS005G002082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G002082P00AtanDown ^ 2) 3 2 q11EdgeS005G002082P00AtanH4 q11EdgeS005G002082P00AtanH3 q11EdgeS005G002082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c382bee60be1a01b : q11EdgeS005G002082P00AtanH2 = N3.frac (135221889586589324147875971136539981788901423307075205736736248707817589157) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G002082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082P00AtanH2_exact : hsum (-q11EdgeS005G002082P00AtanDown ^ 2) 2 4 = q11EdgeS005G002082P00AtanH2 := by
  have hBridge1 : q11EdgeS005G002082P00AtanDown = N3.frac (101665263573) (1099511627776) := by simp only [q11EdgeS005G002082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (101665263573 : Int) * (101665263573 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10335825817367560726329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G002082P00AtanDown * q11EdgeS005G002082P00AtanDown) = N3.frac (10335825817367560726329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P00AtanDown ^ 2) = (q11EdgeS005G002082P00AtanDown * q11EdgeS005G002082P00AtanDown) := pow_two q11EdgeS005G002082P00AtanDown
  have hBridge8 : (q11EdgeS005G002082P00AtanDown ^ 2) = N3.frac (10335825817367560726329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G002082P00AtanDown ^ 2)) = N3.frac (-10335825817367560726329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10335825817367560726329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G002082P00AtanH2 = N3.frac (135221889586589324147875971136539981788901423307075205736736248707817589157) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c382bee60be1a01b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G002082P00AtanH3 = N3.frac (15970362038405060337232851334406965020596094429911) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_eb1efbd690b0b79d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-10335825817367560726329 : Int) * (15970362038405060337232851334406965020596094429911 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-165066880269253846007587284132948785962967350469490807725485758342826719 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G002082P00AtanDown ^ 2)) * q11EdgeS005G002082P00AtanH3) = N3.frac (-165066880269253846007587284132948785962967350469490807725485758342826719) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-165066880269253846007587284132948785962967350469490807725485758342826719 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135221889586589324147875971136539981788901423307075205736736248707817589157 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G002082P00AtanDown ^ 2)) * q11EdgeS005G002082P00AtanH3)) = N3.frac (135221889586589324147875971136539981788901423307075205736736248707817589157) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135221889586589324147875971136539981788901423307075205736736248707817589157 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135221889586589324147875971136539981788901423307075205736736248707817589157 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G002082P00AtanDown ^ 2)) * q11EdgeS005G002082P00AtanH3)) = q11EdgeS005G002082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G002082P00AtanDown ^ 2) 2 3 q11EdgeS005G002082P00AtanH3 q11EdgeS005G002082P00AtanH2 q11EdgeS005G002082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_1b44139da7d913c3 : q11EdgeS005G002082P00AtanH1 = N3.frac (818162119137163494773714683070151682261701270956040545019262792581936946992940907497720437566137801) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G002082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082P00AtanH1_exact : hsum (-q11EdgeS005G002082P00AtanDown ^ 2) 1 5 = q11EdgeS005G002082P00AtanH1 := by
  have hBridge1 : q11EdgeS005G002082P00AtanDown = N3.frac (101665263573) (1099511627776) := by simp only [q11EdgeS005G002082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (101665263573 : Int) * (101665263573 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10335825817367560726329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G002082P00AtanDown * q11EdgeS005G002082P00AtanDown) = N3.frac (10335825817367560726329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P00AtanDown ^ 2) = (q11EdgeS005G002082P00AtanDown * q11EdgeS005G002082P00AtanDown) := pow_two q11EdgeS005G002082P00AtanDown
  have hBridge8 : (q11EdgeS005G002082P00AtanDown ^ 2) = N3.frac (10335825817367560726329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G002082P00AtanDown ^ 2)) = N3.frac (-10335825817367560726329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10335825817367560726329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G002082P00AtanH1 = N3.frac (818162119137163494773714683070151682261701270956040545019262792581936946992940907497720437566137801) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1b44139da7d913c3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G002082P00AtanH2 = N3.frac (135221889586589324147875971136539981788901423307075205736736248707817589157) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c382bee60be1a01b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-10335825817367560726329 : Int) * (135221889586589324147875971136539981788901423307075205736736248707817589157 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-1397629897462295649456224601708627286779990050423590470116075476539215810868568087039988634814653 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G002082P00AtanDown ^ 2)) * q11EdgeS005G002082P00AtanH2) = N3.frac (-1397629897462295649456224601708627286779990050423590470116075476539215810868568087039988634814653) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-1397629897462295649456224601708627286779990050423590470116075476539215810868568087039988634814653 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (818162119137163494773714683070151682261701270956040545019262792581936946992940907497720437566137801 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G002082P00AtanDown ^ 2)) * q11EdgeS005G002082P00AtanH2)) = N3.frac (818162119137163494773714683070151682261701270956040545019262792581936946992940907497720437566137801) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (818162119137163494773714683070151682261701270956040545019262792581936946992940907497720437566137801 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (818162119137163494773714683070151682261701270956040545019262792581936946992940907497720437566137801 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G002082P00AtanDown ^ 2)) * q11EdgeS005G002082P00AtanH2)) = q11EdgeS005G002082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G002082P00AtanDown ^ 2) 1 4 q11EdgeS005G002082P00AtanH2 q11EdgeS005G002082P00AtanH1 q11EdgeS005G002082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e93110f859a54ea6 : q11EdgeS005G002082P00AtanH0 = N3.frac (991347409345536457525463203074764805902259013593023896345830294991871616729839413010429209712972977684656385968137497328917) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G002082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082P00AtanH0_exact : hsum (-q11EdgeS005G002082P00AtanDown ^ 2) 0 6 = q11EdgeS005G002082P00AtanH0 := by
  have hBridge1 : q11EdgeS005G002082P00AtanDown = N3.frac (101665263573) (1099511627776) := by simp only [q11EdgeS005G002082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (101665263573 : Int) * (101665263573 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10335825817367560726329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G002082P00AtanDown * q11EdgeS005G002082P00AtanDown) = N3.frac (10335825817367560726329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P00AtanDown ^ 2) = (q11EdgeS005G002082P00AtanDown * q11EdgeS005G002082P00AtanDown) := pow_two q11EdgeS005G002082P00AtanDown
  have hBridge8 : (q11EdgeS005G002082P00AtanDown ^ 2) = N3.frac (10335825817367560726329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G002082P00AtanDown ^ 2)) = N3.frac (-10335825817367560726329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10335825817367560726329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G002082P00AtanH0 = N3.frac (991347409345536457525463203074764805902259013593023896345830294991871616729839413010429209712972977684656385968137497328917) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e93110f859a54ea6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G002082P00AtanH1 = N3.frac (818162119137163494773714683070151682261701270956040545019262792581936946992940907497720437566137801) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1b44139da7d913c3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-10335825817367560726329 : Int) * (818162119137163494773714683070151682261701270956040545019262792581936946992940907497720437566137801 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-2818793717923349492065678146394765714677716646227156093973557276277717746644446921984251299880087418166335241370287620843 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G002082P00AtanDown ^ 2)) * q11EdgeS005G002082P00AtanH1) = N3.frac (-2818793717923349492065678146394765714677716646227156093973557276277717746644446921984251299880087418166335241370287620843) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-2818793717923349492065678146394765714677716646227156093973557276277717746644446921984251299880087418166335241370287620843 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (991347409345536457525463203074764805902259013593023896345830294991871616729839413010429209712972977684656385968137497328917 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G002082P00AtanDown ^ 2)) * q11EdgeS005G002082P00AtanH1)) = N3.frac (991347409345536457525463203074764805902259013593023896345830294991871616729839413010429209712972977684656385968137497328917) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (991347409345536457525463203074764805902259013593023896345830294991871616729839413010429209712972977684656385968137497328917 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (991347409345536457525463203074764805902259013593023896345830294991871616729839413010429209712972977684656385968137497328917 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G002082P00AtanDown ^ 2)) * q11EdgeS005G002082P00AtanH1)) = q11EdgeS005G002082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G002082P00AtanDown ^ 2) 0 5 q11EdgeS005G002082P00AtanH1 q11EdgeS005G002082P00AtanH0 q11EdgeS005G002082P00AtanH1_exact hBridge33
theorem q11EdgeS005G002082P00AtanP0_exact : (q11EdgeS005G002082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G002082P00AtanP0 := by
  have hBridge1 : q11EdgeS005G002082P00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G002082P00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G002082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b84382a7e28b12d8 : q11EdgeS005G002082P00AtanP1 = N3.frac (10335825817367560726329) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G002082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082P00AtanP1_exact : (q11EdgeS005G002082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G002082P00AtanP1 := by
  have hBridge1 : q11EdgeS005G002082P00AtanP1 = N3.frac (10335825817367560726329) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b84382a7e28b12d8
  have hBridge2 : q11EdgeS005G002082P00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G002082P00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G002082P00AtanDown = N3.frac (101665263573) (1099511627776) := by simp only [q11EdgeS005G002082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (101665263573 : Int) * (101665263573 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10335825817367560726329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G002082P00AtanDown * q11EdgeS005G002082P00AtanDown) = N3.frac (10335825817367560726329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082P00AtanDown ^ 2) = (q11EdgeS005G002082P00AtanDown * q11EdgeS005G002082P00AtanDown) := pow_two q11EdgeS005G002082P00AtanDown
  have hBridge10 : (q11EdgeS005G002082P00AtanDown ^ 2) = N3.frac (10335825817367560726329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (10335825817367560726329 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10335825817367560726329 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G002082P00AtanP0 * (q11EdgeS005G002082P00AtanDown ^ 2)) = N3.frac (10335825817367560726329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10335825817367560726329 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (10335825817367560726329 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G002082P00AtanP0 * (q11EdgeS005G002082P00AtanDown ^ 2)) = q11EdgeS005G002082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082P00AtanDown ^ 2) 0 q11EdgeS005G002082P00AtanP0 q11EdgeS005G002082P00AtanP1 q11EdgeS005G002082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_7c703da1b82cdf9a : q11EdgeS005G002082P00AtanP2 = N3.frac (106829295326961804778148200559125502033816241) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G002082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082P00AtanP2_exact : (q11EdgeS005G002082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G002082P00AtanP2 := by
  have hBridge1 : q11EdgeS005G002082P00AtanP2 = N3.frac (106829295326961804778148200559125502033816241) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7c703da1b82cdf9a
  have hBridge2 : q11EdgeS005G002082P00AtanP1 = N3.frac (10335825817367560726329) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b84382a7e28b12d8
  have hBridge3 : q11EdgeS005G002082P00AtanDown = N3.frac (101665263573) (1099511627776) := by simp only [q11EdgeS005G002082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (101665263573 : Int) * (101665263573 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10335825817367560726329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G002082P00AtanDown * q11EdgeS005G002082P00AtanDown) = N3.frac (10335825817367560726329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082P00AtanDown ^ 2) = (q11EdgeS005G002082P00AtanDown * q11EdgeS005G002082P00AtanDown) := pow_two q11EdgeS005G002082P00AtanDown
  have hBridge10 : (q11EdgeS005G002082P00AtanDown ^ 2) = N3.frac (10335825817367560726329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10335825817367560726329 : Int) * (10335825817367560726329 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (106829295326961804778148200559125502033816241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G002082P00AtanP1 * (q11EdgeS005G002082P00AtanDown ^ 2)) = N3.frac (106829295326961804778148200559125502033816241) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (106829295326961804778148200559125502033816241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (106829295326961804778148200559125502033816241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G002082P00AtanP1 * (q11EdgeS005G002082P00AtanDown ^ 2)) = q11EdgeS005G002082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082P00AtanDown ^ 2) 1 q11EdgeS005G002082P00AtanP1 q11EdgeS005G002082P00AtanP2 q11EdgeS005G002082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_d3ec43c3962b477f : q11EdgeS005G002082P00AtanP3 = N3.frac (1104168988691595531382491455292200054169320444198310161261676509289) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G002082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082P00AtanP3_exact : (q11EdgeS005G002082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G002082P00AtanP3 := by
  have hBridge1 : q11EdgeS005G002082P00AtanP3 = N3.frac (1104168988691595531382491455292200054169320444198310161261676509289) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d3ec43c3962b477f
  have hBridge2 : q11EdgeS005G002082P00AtanP2 = N3.frac (106829295326961804778148200559125502033816241) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7c703da1b82cdf9a
  have hBridge3 : q11EdgeS005G002082P00AtanDown = N3.frac (101665263573) (1099511627776) := by simp only [q11EdgeS005G002082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (101665263573 : Int) * (101665263573 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10335825817367560726329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G002082P00AtanDown * q11EdgeS005G002082P00AtanDown) = N3.frac (10335825817367560726329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082P00AtanDown ^ 2) = (q11EdgeS005G002082P00AtanDown * q11EdgeS005G002082P00AtanDown) := pow_two q11EdgeS005G002082P00AtanDown
  have hBridge10 : (q11EdgeS005G002082P00AtanDown ^ 2) = N3.frac (10335825817367560726329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (106829295326961804778148200559125502033816241 : Int) * (10335825817367560726329 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1104168988691595531382491455292200054169320444198310161261676509289 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G002082P00AtanP2 * (q11EdgeS005G002082P00AtanDown ^ 2)) = N3.frac (1104168988691595531382491455292200054169320444198310161261676509289) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1104168988691595531382491455292200054169320444198310161261676509289 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1104168988691595531382491455292200054169320444198310161261676509289 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G002082P00AtanP2 * (q11EdgeS005G002082P00AtanDown ^ 2)) = q11EdgeS005G002082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082P00AtanDown ^ 2) 2 q11EdgeS005G002082P00AtanP2 q11EdgeS005G002082P00AtanP3 q11EdgeS005G002082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_7ec25d0a45e76987 : q11EdgeS005G002082P00AtanP4 = N3.frac (11412498340055223299658429126283861871432898019329650599759749154399449450899502155370081) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G002082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082P00AtanP4_exact : (q11EdgeS005G002082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G002082P00AtanP4 := by
  have hBridge1 : q11EdgeS005G002082P00AtanP4 = N3.frac (11412498340055223299658429126283861871432898019329650599759749154399449450899502155370081) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7ec25d0a45e76987
  have hBridge2 : q11EdgeS005G002082P00AtanP3 = N3.frac (1104168988691595531382491455292200054169320444198310161261676509289) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d3ec43c3962b477f
  have hBridge3 : q11EdgeS005G002082P00AtanDown = N3.frac (101665263573) (1099511627776) := by simp only [q11EdgeS005G002082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (101665263573 : Int) * (101665263573 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10335825817367560726329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G002082P00AtanDown * q11EdgeS005G002082P00AtanDown) = N3.frac (10335825817367560726329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082P00AtanDown ^ 2) = (q11EdgeS005G002082P00AtanDown * q11EdgeS005G002082P00AtanDown) := pow_two q11EdgeS005G002082P00AtanDown
  have hBridge10 : (q11EdgeS005G002082P00AtanDown ^ 2) = N3.frac (10335825817367560726329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1104168988691595531382491455292200054169320444198310161261676509289 : Int) * (10335825817367560726329 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (11412498340055223299658429126283861871432898019329650599759749154399449450899502155370081 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G002082P00AtanP3 * (q11EdgeS005G002082P00AtanDown ^ 2)) = N3.frac (11412498340055223299658429126283861871432898019329650599759749154399449450899502155370081) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11412498340055223299658429126283861871432898019329650599759749154399449450899502155370081 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (11412498340055223299658429126283861871432898019329650599759749154399449450899502155370081 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G002082P00AtanP3 * (q11EdgeS005G002082P00AtanDown ^ 2)) = q11EdgeS005G002082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082P00AtanDown ^ 2) 3 q11EdgeS005G002082P00AtanP3 q11EdgeS005G002082P00AtanP4 q11EdgeS005G002082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_6e2f364540c75533 : q11EdgeS005G002082P00AtanP5 = N3.frac (117957594983807208365408723755102229028482147265410552914556541163619232637283453455891569623793504980155562649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G002082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082P00AtanP5_exact : (q11EdgeS005G002082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G002082P00AtanP5 := by
  have hBridge1 : q11EdgeS005G002082P00AtanP5 = N3.frac (117957594983807208365408723755102229028482147265410552914556541163619232637283453455891569623793504980155562649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6e2f364540c75533
  have hBridge2 : q11EdgeS005G002082P00AtanP4 = N3.frac (11412498340055223299658429126283861871432898019329650599759749154399449450899502155370081) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7ec25d0a45e76987
  have hBridge3 : q11EdgeS005G002082P00AtanDown = N3.frac (101665263573) (1099511627776) := by simp only [q11EdgeS005G002082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (101665263573 : Int) * (101665263573 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10335825817367560726329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G002082P00AtanDown * q11EdgeS005G002082P00AtanDown) = N3.frac (10335825817367560726329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082P00AtanDown ^ 2) = (q11EdgeS005G002082P00AtanDown * q11EdgeS005G002082P00AtanDown) := pow_two q11EdgeS005G002082P00AtanDown
  have hBridge10 : (q11EdgeS005G002082P00AtanDown ^ 2) = N3.frac (10335825817367560726329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11412498340055223299658429126283861871432898019329650599759749154399449450899502155370081 : Int) * (10335825817367560726329 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (117957594983807208365408723755102229028482147265410552914556541163619232637283453455891569623793504980155562649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G002082P00AtanP4 * (q11EdgeS005G002082P00AtanDown ^ 2)) = N3.frac (117957594983807208365408723755102229028482147265410552914556541163619232637283453455891569623793504980155562649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (117957594983807208365408723755102229028482147265410552914556541163619232637283453455891569623793504980155562649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (117957594983807208365408723755102229028482147265410552914556541163619232637283453455891569623793504980155562649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G002082P00AtanP4 * (q11EdgeS005G002082P00AtanDown ^ 2)) = q11EdgeS005G002082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082P00AtanDown ^ 2) 4 q11EdgeS005G002082P00AtanP4 q11EdgeS005G002082P00AtanP5 q11EdgeS005G002082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b2cb66fb2bb28d1c : q11EdgeS005G002082P00AtanP6 = N3.frac (1219189155588220820462160041245502279609210897650782149995801937232814775997201186954875484427958856745999351074513766571676103285521) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G002082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082P00AtanP6_exact : (q11EdgeS005G002082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G002082P00AtanP6 := by
  have hBridge1 : q11EdgeS005G002082P00AtanP6 = N3.frac (1219189155588220820462160041245502279609210897650782149995801937232814775997201186954875484427958856745999351074513766571676103285521) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_b2cb66fb2bb28d1c
  have hBridge2 : q11EdgeS005G002082P00AtanP5 = N3.frac (117957594983807208365408723755102229028482147265410552914556541163619232637283453455891569623793504980155562649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6e2f364540c75533
  have hBridge3 : q11EdgeS005G002082P00AtanDown = N3.frac (101665263573) (1099511627776) := by simp only [q11EdgeS005G002082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (101665263573 : Int) * (101665263573 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10335825817367560726329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G002082P00AtanDown * q11EdgeS005G002082P00AtanDown) = N3.frac (10335825817367560726329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082P00AtanDown ^ 2) = (q11EdgeS005G002082P00AtanDown * q11EdgeS005G002082P00AtanDown) := pow_two q11EdgeS005G002082P00AtanDown
  have hBridge10 : (q11EdgeS005G002082P00AtanDown ^ 2) = N3.frac (10335825817367560726329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (117957594983807208365408723755102229028482147265410552914556541163619232637283453455891569623793504980155562649 : Int) * (10335825817367560726329 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1219189155588220820462160041245502279609210897650782149995801937232814775997201186954875484427958856745999351074513766571676103285521 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G002082P00AtanP5 * (q11EdgeS005G002082P00AtanDown ^ 2)) = N3.frac (1219189155588220820462160041245502279609210897650782149995801937232814775997201186954875484427958856745999351074513766571676103285521) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1219189155588220820462160041245502279609210897650782149995801937232814775997201186954875484427958856745999351074513766571676103285521 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1219189155588220820462160041245502279609210897650782149995801937232814775997201186954875484427958856745999351074513766571676103285521 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G002082P00AtanP5 * (q11EdgeS005G002082P00AtanDown ^ 2)) = q11EdgeS005G002082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082P00AtanDown ^ 2) 5 q11EdgeS005G002082P00AtanP5 q11EdgeS005G002082P00AtanP6 q11EdgeS005G002082P00AtanP5_exact hBridge19
def q11EdgeS005G002082P00AtanSeries : QI := ⟨((1583950014957329861480902948998750279681024057117778575204137116586546388139394973500757694033850465211459329631089016136352085106034751110044614349214570611803 : Rat) / (5005 * 2 ^ 520)), ((1583950014973049653849107619344001310911583776534202385840573419430813942377410013203229783160240795673636065607356090891932738853814289592999871426252065373093 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS005G002082P00AtanShifted : QI := ⟨((1205325702863802698806270744140004625411528835164664486462831323576544092426120824904848394369175624115712308390919720418831969339927929287018694106466035043942374230891980651 : Rat) / (477313995361328125 * 2 ^ 520)), ((1205325702865301855031988653618166235255956127622829178117289661806951442587198771044096661632859225946444028502482674823606762751853885949215154339392097214202895786391869589 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS005G002082P00AtanPositive : QI := ⟨((1368160183630308914965007860589100259958425296147384883870241707823339352322212523690192888111572701996520063275056557888640927854783013540463042547120674357295428628291020651 : Rat) / (477313995361328125 * 2 ^ 520)), ((1368160183631808071198917430063521964832560595821860642403122192773969472118972406478101730200759001900847166792665087446685815193738189280360068964552814723671904824083323029 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS005G002082P00AtanValue : QI := ⟨((918194866027 : Rat) / 1099511627776), ((918194866029 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_c37a1729c46dd11d : q11EdgeS005G002082P00AtanSeries.lo = N3.frac (1583950014957329861480902948998750279681024057117778575204137116586546388139394973500757694033850465211459329631089016136352085106034751110044614349214570611803) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G002082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_726219ac2e833590 : q11EdgeS005G002082P00AtanSeries.hi = N3.frac (1583950014973049653849107619344001310911583776534202385840573419430813942377410013203229783160240795673636065607356090891932738853814289592999871426252065373093) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G002082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082P00AtanSeries_exact : atser q11EdgeS005G002082P00AtanRatio = q11EdgeS005G002082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G002082P00AtanRatio q11EdgeS005G002082P00AtanDown q11EdgeS005G002082P00AtanUp q11EdgeS005G002082P00AtanH0 q11EdgeS005G002082P00AtanP6 q11EdgeS005G002082P00AtanSeries
    q11EdgeS005G002082P00AtanDown_exact q11EdgeS005G002082P00AtanUp_exact q11EdgeS005G002082P00AtanH0_exact q11EdgeS005G002082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G002082P00AtanDown = N3.frac (101665263573) (1099511627776) := by simp only [q11EdgeS005G002082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G002082P00AtanUp = N3.frac (50832631787) (549755813888) := by simp only [q11EdgeS005G002082P00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G002082P00AtanH0 = N3.frac (991347409345536457525463203074764805902259013593023896345830294991871616729839413010429209712972977684656385968137497328917) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e93110f859a54ea6
  have hBridge7 : q11EdgeS005G002082P00AtanP6 = N3.frac (1219189155588220820462160041245502279609210897650782149995801937232814775997201186954875484427958856745999351074513766571676103285521) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_b2cb66fb2bb28d1c
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (101665263573 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G002082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (101665263573 : Int) * (991347409345536457525463203074764805902259013593023896345830294991871616729839413010429209712972977684656385968137497328917 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (100785595663524687385406935899508788017037348693049764176086268499876969807416760257668891003327489453737238757388317445848930279640441 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G002082P00AtanDown * q11EdgeS005G002082P00AtanH0) = N3.frac (100785595663524687385406935899508788017037348693049764176086268499876969807416760257668891003327489453737238757388317445848930279640441) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (101665263573 : Int) * (1219189155588220820462160041245502279609210897650782149995801937232814775997201186954875484427958856745999351074513766571676103285521 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (123949186848219775566411812266132540457242769348210693788926824792278116466444412582075865381764494301481773140277402841326447636908063739626533 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G002082P00AtanDown * q11EdgeS005G002082P00AtanP6) = N3.frac (123949186848219775566411812266132540457242769348210693788926824792278116466444412582075865381764494301481773140277402841326447636908063739626533) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (123949186848219775566411812266132540457242769348210693788926824792278116466444412582075865381764494301481773140277402841326447636908063739626533 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (123949186848219775566411812266132540457242769348210693788926824792278116466444412582075865381764494301481773140277402841326447636908063739626533 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G002082P00AtanDown * q11EdgeS005G002082P00AtanP6) / (13 : Rat)) = N3.frac (123949186848219775566411812266132540457242769348210693788926824792278116466444412582075865381764494301481773140277402841326447636908063739626533) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((100785595663524687385406935899508788017037348693049764176086268499876969807416760257668891003327489453737238757388317445848930279640441 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (123949186848219775566411812266132540457242769348210693788926824792278116466444412582075865381764494301481773140277402841326447636908063739626533 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1583950014957329861480902948998750279681024057117778575204137116586546388139394973500757694033850465211459329631089016136352085106034751110044614349214570611803 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G002082P00AtanDown * q11EdgeS005G002082P00AtanH0) - ((q11EdgeS005G002082P00AtanDown * q11EdgeS005G002082P00AtanP6) / (13 : Rat))) = N3.frac (1583950014957329861480902948998750279681024057117778575204137116586546388139394973500757694033850465211459329631089016136352085106034751110044614349214570611803) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((100785595663524687385406935899508788017037348693049764176086268499876969807416760257668891003327489453737238757388317445848930279640441 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (123949186848219775566411812266132540457242769348210693788926824792278116466444412582075865381764494301481773140277402841326447636908063739626533 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1583950014957425302354776078225936416776468979173930652136535238820763861794485027650436856231538663627803288291701157101670098706222572474725033558294083042213 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G002082P00AtanDown * q11EdgeS005G002082P00AtanH0) + ((q11EdgeS005G002082P00AtanDown * q11EdgeS005G002082P00AtanP6) / (13 : Rat))) = N3.frac (1583950014957425302354776078225936416776468979173930652136535238820763861794485027650436856231538663627803288291701157101670098706222572474725033558294083042213) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((50832631787 : Int) * 1099511627776 - (101665263573 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G002082P00AtanUp - q11EdgeS005G002082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((1583950014957425302354776078225936416776468979173930652136535238820763861794485027650436856231538663627803288291701157101670098706222572474725033558294083042213 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1583950014973049653849107619344001310911583776534202385840573419430813942377410013203229783160240795673636065607356090891932738853814289592999871426252065373093 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G002082P00AtanDown * q11EdgeS005G002082P00AtanH0) + ((q11EdgeS005G002082P00AtanDown * q11EdgeS005G002082P00AtanP6) / (13 : Rat))) + (q11EdgeS005G002082P00AtanUp - q11EdgeS005G002082P00AtanDown)) = N3.frac (1583950014973049653849107619344001310911583776534202385840573419430813942377410013203229783160240795673636065607356090891932738853814289592999871426252065373093) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G002082P00AtanSeries.lo = N3.frac (1583950014957329861480902948998750279681024057117778575204137116586546388139394973500757694033850465211459329631089016136352085106034751110044614349214570611803) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c37a1729c46dd11d
  have hBridge52 : q11EdgeS005G002082P00AtanSeries.hi = N3.frac (1583950014973049653849107619344001310911583776534202385840573419430813942377410013203229783160240795673636065607356090891932738853814289592999871426252065373093) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_726219ac2e833590
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (1583950014957329861480902948998750279681024057117778575204137116586546388139394973500757694033850465211459329631089016136352085106034751110044614349214570611803 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1583950014957329861480902948998750279681024057117778575204137116586546388139394973500757694033850465211459329631089016136352085106034751110044614349214570611803 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G002082P00AtanDown * q11EdgeS005G002082P00AtanH0) - ((q11EdgeS005G002082P00AtanDown * q11EdgeS005G002082P00AtanP6) / (13 : Rat))) = q11EdgeS005G002082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (1583950014973049653849107619344001310911583776534202385840573419430813942377410013203229783160240795673636065607356090891932738853814289592999871426252065373093 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1583950014973049653849107619344001310911583776534202385840573419430813942377410013203229783160240795673636065607356090891932738853814289592999871426252065373093 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G002082P00AtanDown * q11EdgeS005G002082P00AtanH0) + ((q11EdgeS005G002082P00AtanDown * q11EdgeS005G002082P00AtanP6) / (13 : Rat))) + (q11EdgeS005G002082P00AtanUp - q11EdgeS005G002082P00AtanDown)) = q11EdgeS005G002082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_fba99382fcdde032 : q11EdgeS005G002082P00AtanShifted.lo = N3.frac (1205325702863802698806270744140004625411528835164664486462831323576544092426120824904848394369175624115712308390919720418831969339927929287018694106466035043942374230891980651) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G002082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c193f1090235bc61 : q11EdgeS005G002082P00AtanShifted.hi = N3.frac (1205325702865301855031988653618166235255956127622829178117289661806951442587198771044096661632859225946444028502482674823606762751853885949215154339392097214202895786391869589) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G002082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082P00AtanShifted_exact : atanS q11EdgeS005G002082P00AtanReduced = q11EdgeS005G002082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G002082P00AtanReduced q11EdgeS005G002082P00AtanRatio q11EdgeS005G002082P00AtanIndex q11EdgeS005G002082P00AtanSeries q11EdgeS005G002082P00AtanShifted
    q11EdgeS005G002082P00AtanIndex_exact q11EdgeS005G002082P00AtanRatio_exact q11EdgeS005G002082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G002082P00AtanSeries.lo = N3.frac (1583950014957329861480902948998750279681024057117778575204137116586546388139394973500757694033850465211459329631089016136352085106034751110044614349214570611803) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c37a1729c46dd11d
  have hBridge9 : q11EdgeS005G002082P00AtanSeries.hi = N3.frac (1583950014973049653849107619344001310911583776534202385840573419430813942377410013203229783160240795673636065607356090891932738853814289592999871426252065373093) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_726219ac2e833590
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((643501108793284386802 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1583950014957329861480902948998750279681024057117778575204137116586546388139394973500757694033850465211459329631089016136352085106034751110044614349214570611803 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1205325702863802698806270744140004625411528835164664486462831323576544092426120824904848394369175624115712308390919720418831969339927929287018694106466035043942374230891980651 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G002082P00AtanSeries.lo) = N3.frac (1205325702863802698806270744140004625411528835164664486462831323576544092426120824904848394369175624115712308390919720418831969339927929287018694106466035043942374230891980651) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((643501108793284386803 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1583950014973049653849107619344001310911583776534202385840573419430813942377410013203229783160240795673636065607356090891932738853814289592999871426252065373093 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1205325702865301855031988653618166235255956127622829178117289661806951442587198771044096661632859225946444028502482674823606762751853885949215154339392097214202895786391869589 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G002082P00AtanSeries.hi) = N3.frac (1205325702865301855031988653618166235255956127622829178117289661806951442587198771044096661632859225946444028502482674823606762751853885949215154339392097214202895786391869589) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G002082P00AtanShifted.lo = N3.frac (1205325702863802698806270744140004625411528835164664486462831323576544092426120824904848394369175624115712308390919720418831969339927929287018694106466035043942374230891980651) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fba99382fcdde032
  have hBridge21 : q11EdgeS005G002082P00AtanShifted.hi = N3.frac (1205325702865301855031988653618166235255956127622829178117289661806951442587198771044096661632859225946444028502482674823606762751853885949215154339392097214202895786391869589) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c193f1090235bc61
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (1205325702863802698806270744140004625411528835164664486462831323576544092426120824904848394369175624115712308390919720418831969339927929287018694106466035043942374230891980651 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1205325702863802698806270744140004625411528835164664486462831323576544092426120824904848394369175624115712308390919720418831969339927929287018694106466035043942374230891980651 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G002082P00AtanSeries.lo) = q11EdgeS005G002082P00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (1205325702865301855031988653618166235255956127622829178117289661806951442587198771044096661632859225946444028502482674823606762751853885949215154339392097214202895786391869589 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1205325702865301855031988653618166235255956127622829178117289661806951442587198771044096661632859225946444028502482674823606762751853885949215154339392097214202895786391869589 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G002082P00AtanSeries.hi) = q11EdgeS005G002082P00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G002082P00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_0e4616402dcefa37 : q11EdgeS005G002082P00AtanPositive.lo = N3.frac (1368160183630308914965007860589100259958425296147384883870241707823339352322212523690192888111572701996520063275056557888640927854783013540463042547120674357295428628291020651) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G002082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6a8457d4438e58b0 : q11EdgeS005G002082P00AtanPositive.hi = N3.frac (1368160183631808071198917430063521964832560595821860642403122192773969472118972406478101730200759001900847166792665087446685815193738189280360068964552814723671904824083323029) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G002082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082P00AtanPositive_exact : atanP q11EdgeS005G002082P00AtanMagnitude = q11EdgeS005G002082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G002082P00AtanMagnitude q11EdgeS005G002082P00AtanReduced q11EdgeS005G002082P00AtanShifted q11EdgeS005G002082P00AtanPositive
    q11EdgeS005G002082P00AtanReduced_exact q11EdgeS005G002082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G002082P00AtanMagnitude = N3.frac (66830842202127157831) (60497995737500000000) := by simp only [q11EdgeS005G002082P00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (60497995737500000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 60497995737500000000 < (66830842202127157831 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G002082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G002082P00AtanShifted.lo = N3.frac (1205325702863802698806270744140004625411528835164664486462831323576544092426120824904848394369175624115712308390919720418831969339927929287018694106466035043942374230891980651) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fba99382fcdde032
  have hBridge24 : q11EdgeS005G002082P00AtanShifted.hi = N3.frac (1205325702865301855031988653618166235255956127622829178117289661806951442587198771044096661632859225946444028502482674823606762751853885949215154339392097214202895786391869589) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c193f1090235bc61
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (1205325702865301855031988653618166235255956127622829178117289661806951442587198771044096661632859225946444028502482674823606762751853885949215154339392097214202895786391869589 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1368160183630308914965007860589100259958425296147384883870241707823339352322212523690192888111572701996520063275056557888640927854783013540463042547120674357295428628291020651 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G002082P00AtanShifted.hi) = N3.frac (1368160183630308914965007860589100259958425296147384883870241707823339352322212523690192888111572701996520063275056557888640927854783013540463042547120674357295428628291020651) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (1205325702863802698806270744140004625411528835164664486462831323576544092426120824904848394369175624115712308390919720418831969339927929287018694106466035043942374230891980651 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1368160183631808071198917430063521964832560595821860642403122192773969472118972406478101730200759001900847166792665087446685815193738189280360068964552814723671904824083323029 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G002082P00AtanShifted.lo) = N3.frac (1368160183631808071198917430063521964832560595821860642403122192773969472118972406478101730200759001900847166792665087446685815193738189280360068964552814723671904824083323029) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G002082P00AtanPositive.lo = N3.frac (1368160183630308914965007860589100259958425296147384883870241707823339352322212523690192888111572701996520063275056557888640927854783013540463042547120674357295428628291020651) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0e4616402dcefa37
  have hBridge46 : q11EdgeS005G002082P00AtanPositive.hi = N3.frac (1368160183631808071198917430063521964832560595821860642403122192773969472118972406478101730200759001900847166792665087446685815193738189280360068964552814723671904824083323029) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6a8457d4438e58b0
  have hInt47 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (1368160183630308914965007860589100259958425296147384883870241707823339352322212523690192888111572701996520063275056557888640927854783013540463042547120674357295428628291020651 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1368160183630308914965007860589100259958425296147384883870241707823339352322212523690192888111572701996520063275056557888640927854783013540463042547120674357295428628291020651 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G002082P00AtanShifted.hi) = q11EdgeS005G002082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (1368160183631808071198917430063521964832560595821860642403122192773969472118972406478101730200759001900847166792665087446685815193738189280360068964552814723671904824083323029 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1368160183631808071198917430063521964832560595821860642403122192773969472118972406478101730200759001900847166792665087446685815193738189280360068964552814723671904824083323029 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G002082P00AtanShifted.lo) = q11EdgeS005G002082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G002082P00AtanValue_exact : atanI q11EdgeS005G002082P00AtanArgument = q11EdgeS005G002082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G002082P00AtanArgument q11EdgeS005G002082P00AtanMagnitude q11EdgeS005G002082P00AtanPositive q11EdgeS005G002082P00AtanValue
    q11EdgeS005G002082P00AtanMagnitude_exact q11EdgeS005G002082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G002082P00AtanArgument = N3.frac (66830842202127157831) (60497995737500000000) := by simp only [q11EdgeS005G002082P00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (60497995737500000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 60497995737500000000 ≤ (66830842202127157831 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G002082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G002082P00AtanPositive.lo = N3.frac (1368160183630308914965007860589100259958425296147384883870241707823339352322212523690192888111572701996520063275056557888640927854783013540463042547120674357295428628291020651) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0e4616402dcefa37
  have hBridge10 : q11EdgeS005G002082P00AtanPositive.hi = N3.frac (1368160183631808071198917430063521964832560595821860642403122192773969472118972406478101730200759001900847166792665087446685815193738189280360068964552814723671904824083323029) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6a8457d4438e58b0
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (918194866027 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (1368160183630308914965007860589100259958425296147384883870241707823339352322212523690192888111572701996520063275056557888640927854783013540463042547120674357295428628291020651 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 717368733093704694979052792100930467769331823774302955246470935981705442028134191030776332961563004139928549862386125066444475174208211653890915433878776015890961025441202176 rfl
  have hInt13 : (1368160183630308914965007860589100259958425296147384883870241707823339352322212523690192888111572701996520063275056557888640927854783013540463042547120674357295428628291020651 : Int) * 1099511627776 < ((918194866027 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 920963266158314310962548651161282907915097520270250971889916393750409523072405423688300348247552026514090235543457690473668761727007427569300012624603911984109038974558797823 rfl
  have hBridge14 : (rdn q11EdgeS005G002082P00AtanPositive.lo) = N3.frac (918194866027) 1099511627776 := root129_rdn_cert (918194866027 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((918194866029 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (1368160183631808071198917430063521964832560595821860642403122192773969472118972406478101730200759001900847166792665087446685815193738189280360068964552814723671904824083323029 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 727376444878134230242220871264293637629306663669492654241677620878931491676210512896268826877654628086919577564286263655469571147317275283586303629712448886401430671016853503 rfl
  have hInt17 : (1368160183631808071198917430063521964832560595821860642403122192773969472118972406478101730200759001900847166792665087446685815193738189280360068964552814723671904824083323029 : Int) * 1099511627776 ≤ (918194866029 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 910955554373884775699380571997919738055122680375061272894709708853183473424329101822807854331460402567099207841557551884643665753898363939604624428770239113598569328983146496 rfl
  have hBridge18 : (rup q11EdgeS005G002082P00AtanPositive.hi) = N3.frac (918194866029) 1099511627776 := root129_rup_cert (918194866029 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G002082P00AtanValue.lo = N3.frac (918194866027) (1099511627776) := by simp only [q11EdgeS005G002082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G002082P00AtanValue.hi = N3.frac (918194866029) (1099511627776) := by simp only [q11EdgeS005G002082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (918194866027 : Int) * 1099511627776 = (918194866027 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G002082P00AtanPositive.lo) = q11EdgeS005G002082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (918194866029 : Int) * 1099511627776 = (918194866029 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G002082P00AtanPositive.hi) = q11EdgeS005G002082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G002082P00 : EV := ⟨⟨((339501035493 : Rat) / 1099511627776), ((339501036967 : Rat) / 1099511627776)⟩, ⟨((546823231765 : Rat) / 1099511627776), ((136705808243 : Rat) / 274877906944)⟩, ⟨((918194866027 : Rat) / 1099511627776), ((918194866029 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G002082P00AtU_exact : edge q11EdgeS005G002082P00U q11EdgeS005G002082Y = q11EdgeS005G002082P00 := by
  refine q11Edge082_exact q11EdgeS005G002082P00U q11EdgeS005G002082Y q11EdgeS005G002082P00LogArgument q11EdgeS005G002082P00AtanArgument q11EdgeS005G002082P00LogValue q11EdgeS005G002082P00AtanValue q11EdgeS005G002082P00
    q11EdgeS005G002082P00LogArgument_exact q11EdgeS005G002082P00AtanArgument_exact q11EdgeS005G002082P00LogValue_exact q11EdgeS005G002082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G002082P00U = N3.frac (601477579819144420479) (493403098902687605000) := by simp only [q11EdgeS005G002082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 493403098902687605000 ≤ (601477579819144420479 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G002082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (98680619780537521 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 98680619780537521 ≤ (108896392327500000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G002082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G002082P00LogValue.lo = N3.frac (546823231765) (549755813888) := by simp only [q11EdgeS005G002082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G002082P00LogValue.hi = N3.frac (136705808243) (137438953472) := by simp only [q11EdgeS005G002082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (546823231765 : Int) * (1099511627776 : Int) = (546823231765 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082P00LogValue.lo) = N3.frac (546823231765) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (136705808243 : Int) * (274877906944 : Int) = (136705808243 : Int) * 2 * 137438953472 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082P00LogValue.hi) = N3.frac (136705808243) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G002082P00AtanValue.lo = N3.frac (918194866027) (1099511627776) := by simp only [q11EdgeS005G002082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G002082P00AtanValue.hi = N3.frac (918194866029) (1099511627776) := by simp only [q11EdgeS005G002082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((546823231765 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-552688396011 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082P00LogValue.lo) - (1 : Rat)) = N3.frac (-552688396011) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (493403098902687605000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (542502444424216767994768916480000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (601477579819144420479 : Int) * (-552688396011 : Int) * (542502444424216767994768916480000 : Int) = (-332429678826821153224898650309269 : Int) * 493403098902687605000 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G002082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082P00LogValue.lo) - (1 : Rat))) = N3.frac (-332429678826821153224898650309269) (542502444424216767994768916480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (98680619780537521 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (3390640277651354799967305728 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (108896392327500000 : Int) * (918194866027 : Int) * (3390640277651354799967305728 : Int) = (3124628386374140412745078125 : Int) * 98680619780537521 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G002082Y * q11EdgeS005G002082P00AtanValue.lo) = N3.frac (3124628386374140412745078125) (3390640277651354799967305728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (542502444424216767994768916480000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (3390640277651354799967305728 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (542502444424216767994768916480000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-332429678826821153224898650309269 : Int) * 3390640277651354799967305728 + (3124628386374140412745078125 : Int) * 542502444424216767994768916480000) * (542502444424216767994768916480000 : Int) = (167510862993041312814313849690731 : Int) * 542502444424216767994768916480000 * 3390640277651354799967305728 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G002082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G002082Y * q11EdgeS005G002082P00AtanValue.lo)) = N3.frac (167510862993041312814313849690731) (542502444424216767994768916480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((136705808243 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-138172098701 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082P00LogValue.hi) - (1 : Rat)) = N3.frac (-138172098701) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (493403098902687605000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (135625611106054191998692229120000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (601477579819144420479 : Int) * (-138172098701 : Int) * (135625611106054191998692229120000 : Int) = (-83107419525209428595797833697779 : Int) * 493403098902687605000 * 274877906944 := by decide +kernel
  have hBridge67 : (q11EdgeS005G002082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082P00LogValue.hi) - (1 : Rat))) = N3.frac (-83107419525209428595797833697779) (135625611106054191998692229120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (98680619780537521 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (3390640277651354799967305728 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (108896392327500000 : Int) * (918194866029 : Int) * (3390640277651354799967305728 : Int) = (3124628386380946437265546875 : Int) * 98680619780537521 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G002082Y * q11EdgeS005G002082P00AtanValue.hi) = N3.frac (3124628386380946437265546875) (3390640277651354799967305728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (135625611106054191998692229120000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (3390640277651354799967305728 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (135625611106054191998692229120000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-83107419525209428595797833697779 : Int) * 3390640277651354799967305728 + (3124628386380946437265546875 : Int) * 135625611106054191998692229120000) * (135625611106054191998692229120000 : Int) = (41877715930028428894824041302221 : Int) * 135625611106054191998692229120000 * 3390640277651354799967305728 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G002082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G002082Y * q11EdgeS005G002082P00AtanValue.hi)) = N3.frac (41877715930028428894824041302221) (135625611106054191998692229120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (542502444424216767994768916480000 : Nat) := by decide +kernel
  have hInt79 : (339501035493 : Int) * 542502444424216767994768916480000 ≤ (167510862993041312814313849690731 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (167510862993041312814313849690731 : Int) * 1099511627776 < ((339501035493 : Int)+1) * 542502444424216767994768916480000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G002082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G002082Y * q11EdgeS005G002082P00AtanValue.lo))) = N3.frac (339501035493) 1099511627776 := root129_rdn_cert (339501035493 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (135625611106054191998692229120000 : Nat) := by decide +kernel
  have hInt83 : ((339501036967 : Int)-1) * 135625611106054191998692229120000 < (41877715930028428894824041302221 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (41877715930028428894824041302221 : Int) * 1099511627776 ≤ (339501036967 : Int) * 135625611106054191998692229120000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G002082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G002082Y * q11EdgeS005G002082P00AtanValue.hi))) = N3.frac (339501036967) 1099511627776 := root129_rup_cert (339501036967 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G002082P00.g.lo = N3.frac (339501035493) (1099511627776) := by simp only [q11EdgeS005G002082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (339501035493 : Int) * 1099511627776 = (339501035493 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G002082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G002082Y * q11EdgeS005G002082P00AtanValue.lo))) = q11EdgeS005G002082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G002082P00.g.hi = N3.frac (339501036967) (1099511627776) := by simp only [q11EdgeS005G002082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (339501036967 : Int) * 1099511627776 = (339501036967 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G002082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G002082Y * q11EdgeS005G002082P00AtanValue.hi))) = q11EdgeS005G002082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G002082P00.l.lo = N3.frac (546823231765) (1099511627776) := by simp only [q11EdgeS005G002082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (546823231765 : Int) * 1099511627776 = (546823231765 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082P00LogValue.lo) = q11EdgeS005G002082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G002082P00.l.hi = N3.frac (136705808243) (274877906944) := by simp only [q11EdgeS005G002082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (136705808243 : Int) * 274877906944 = (136705808243 : Int) * 274877906944 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082P00LogValue.hi) = q11EdgeS005G002082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G002082P00.a.lo = N3.frac (918194866027) (1099511627776) := by simp only [q11EdgeS005G002082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (918194866027 : Int) * 1099511627776 = (918194866027 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G002082P00AtanValue.lo = q11EdgeS005G002082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G002082P00.a.hi = N3.frac (918194866029) (1099511627776) := by simp only [q11EdgeS005G002082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (918194866029 : Int) * 1099511627776 = (918194866029 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G002082P00AtanValue.hi = q11EdgeS005G002082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G002082P00_exact : edge (q11EdgeS005G002082X - pinnedEdge 0) q11EdgeS005G002082Y = q11EdgeS005G002082P00 := by
  rw [q11EdgeS005G002082P00U_exact]
  exact q11EdgeS005G002082P00AtU_exact

end Li2Lean.P0.Q11Data
end
