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

def q11EdgeS005G002082E2U : Rat := ((-261977843260558888271 : Rat) / 493403098902687605000)
def q11EdgeS005G002082E2LogArgument : Rat := ((365092996908073981796726343163019461369441 : Rat) / 243446618006775326481245492220636025000000)
def q11EdgeS005G002082E2AtanArgument : Rat := ((-261977843260558888271 : Rat) / 544481961637500000000)
theorem q11EdgeS005G002082E2U_exact : q11EdgeS005G002082X - 2 = q11EdgeS005G002082E2U := by
  have hBridge1 : q11EdgeS005G002082X = N3.frac (724828354544816321729) (493403098902687605000) := by simp only [q11EdgeS005G002082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (493403098902687605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (493403098902687605000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((724828354544816321729 : Int) * 1 - (2 : Int) * 493403098902687605000) * (493403098902687605000 : Int) = (-261977843260558888271 : Int) * 493403098902687605000 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G002082X - (2 : Rat)) = N3.frac (-261977843260558888271) (493403098902687605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G002082E2U = N3.frac (-261977843260558888271) (493403098902687605000) := by simp only [q11EdgeS005G002082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (493403098902687605000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (493403098902687605000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-261977843260558888271 : Int) * 493403098902687605000 = (-261977843260558888271 : Int) * 493403098902687605000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G002082X - (2 : Rat)) = q11EdgeS005G002082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G002082E2LogArgument_exact : q11EdgeS005G002082E2U ^ 2 + q11EdgeS005G002082Y ^ 2 = q11EdgeS005G002082E2LogArgument := by
  have hBridge1 : q11EdgeS005G002082E2U = N3.frac (-261977843260558888271) (493403098902687605000) := by simp only [q11EdgeS005G002082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (493403098902687605000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (493403098902687605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (243446618006775326481245492220636025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-261977843260558888271 : Int) * (-261977843260558888271 : Int) * (243446618006775326481245492220636025000000 : Int) = (68632390359453960115320093163019461369441 : Int) * 493403098902687605000 * 493403098902687605000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G002082E2U * q11EdgeS005G002082E2U) = N3.frac (68632390359453960115320093163019461369441) (243446618006775326481245492220636025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082E2U ^ 2) = (q11EdgeS005G002082E2U * q11EdgeS005G002082E2U) := pow_two q11EdgeS005G002082E2U
  have hBridge8 : (q11EdgeS005G002082E2U ^ 2) = N3.frac (68632390359453960115320093163019461369441) (243446618006775326481245492220636025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((68632390359453960115320093163019461369441 : Int) * 9737864720271013059249819688825441 + (11858424261944800867256250000000000 : Int) * 243446618006775326481245492220636025000000) * (243446618006775326481245492220636025000000 : Int) = (365092996908073981796726343163019461369441 : Int) * 243446618006775326481245492220636025000000 * 9737864720271013059249819688825441 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G002082E2U ^ 2) + (q11EdgeS005G002082Y ^ 2)) = N3.frac (365092996908073981796726343163019461369441) (243446618006775326481245492220636025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G002082E2LogArgument = N3.frac (365092996908073981796726343163019461369441) (243446618006775326481245492220636025000000) := by simp only [q11EdgeS005G002082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (243446618006775326481245492220636025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (243446618006775326481245492220636025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (365092996908073981796726343163019461369441 : Int) * 243446618006775326481245492220636025000000 = (365092996908073981796726343163019461369441 : Int) * 243446618006775326481245492220636025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G002082E2U ^ 2) + (q11EdgeS005G002082Y ^ 2)) = q11EdgeS005G002082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G002082E2AtanArgument_exact : q11EdgeS005G002082E2U / q11EdgeS005G002082Y = q11EdgeS005G002082E2AtanArgument := by
  have hBridge1 : q11EdgeS005G002082E2U = N3.frac (-261977843260558888271) (493403098902687605000) := by simp only [q11EdgeS005G002082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G002082Y = N3.frac (108896392327500000) (98680619780537521) := by simp only [q11EdgeS005G002082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (493403098902687605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (98680619780537521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (544481961637500000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (108896392327500000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-261977843260558888271 : Int) * 98680619780537521 * (544481961637500000000 : Int) = (-261977843260558888271 : Int) * 493403098902687605000 * (108896392327500000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G002082E2U / q11EdgeS005G002082Y) = N3.frac (-261977843260558888271) (544481961637500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G002082E2AtanArgument = N3.frac (-261977843260558888271) (544481961637500000000) := by simp only [q11EdgeS005G002082E2AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (544481961637500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (544481961637500000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-261977843260558888271 : Int) * 544481961637500000000 = (-261977843260558888271 : Int) * 544481961637500000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G002082E2U / q11EdgeS005G002082Y) = q11EdgeS005G002082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G002082E2LogK : Int := 1
def q11EdgeS005G002082E2LogDown : Rat := ((412229997901 : Rat) / 549755813888)
def q11EdgeS005G002082E2LogUp : Rat := ((824459995803 : Rat) / 1099511627776)
def q11EdgeS005G002082E2LogY : Rat := ((-137525815987 : Rat) / 961985811789)
theorem q11EdgeS005G002082E2LogK_exact : logRed q11EdgeS005G002082E2LogArgument = q11EdgeS005G002082E2LogK := by
  have hBridge1 : q11EdgeS005G002082E2LogArgument = N3.frac (365092996908073981796726343163019461369441) (243446618006775326481245492220636025000000) := by simp only [q11EdgeS005G002082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (243446618006775326481245492220636025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-10023700061297473970287008240830607279839 : Int) * 365092996908073981796726343163019461369441 + (15032382562755052717096848890284963426674 : Int) * 243446618006775326481245492220636025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G002082E2LogArgument.num = (365092996908073981796726343163019461369441 : Int) ∧ q11EdgeS005G002082E2LogArgument.den = (243446618006775326481245492220636025000000 : Nat) := N3.canonical hInt2 (-10023700061297473970287008240830607279839) (15032382562755052717096848890284963426674) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 365092996908073981796726343163019461369441 := by decide +kernel
  have hInt6 : (365092996908073981796726343163019461369441 : Nat) < 2 ^ (138 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 365092996908073981796726343163019461369441 = 138 := N3.log2 hInt5 hInt6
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
  have hInt21 : (365092996908073981796726343163019461369441 : Int) * 1 * (486893236013550652962490984441272050000000 : Int) = (365092996908073981796726343163019461369441 : Int) * 243446618006775326481245492220636025000000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G002082E2LogArgument / pow2z (1 : Int)) = N3.frac (365092996908073981796726343163019461369441) (486893236013550652962490984441272050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (486893236013550652962490984441272050000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (365092996908073981796726343163019461369441 : Int) * 3 ≤ (4 : Int) * 486893236013550652962490984441272050000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G002082E2LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (486893236013550652962490984441272050000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 486893236013550652962490984441272050000000 ≤ (365092996908073981796726343163019461369441 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G002082E2LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (138 : Int) - 137 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G002082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G002082E2LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 365092996908073981796726343163019461369441 : Int) - (Nat.log2 243446618006775326481245492220636025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G002082E2LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G002082E2LogDown_exact : rdn (q11EdgeS005G002082E2LogArgument / pow2z q11EdgeS005G002082E2LogK) = q11EdgeS005G002082E2LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G002082E2LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G002082E2LogK]
  have hBridge8 : pow2z q11EdgeS005G002082E2LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082E2LogArgument = N3.frac (365092996908073981796726343163019461369441) (243446618006775326481245492220636025000000) := by simp only [q11EdgeS005G002082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (243446618006775326481245492220636025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (486893236013550652962490984441272050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (365092996908073981796726343163019461369441 : Int) * 1 * (486893236013550652962490984441272050000000 : Int) = (365092996908073981796726343163019461369441 : Int) * 243446618006775326481245492220636025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G002082E2LogArgument / pow2z q11EdgeS005G002082E2LogK) = N3.frac (365092996908073981796726343163019461369441) (486893236013550652962490984441272050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (486893236013550652962490984441272050000000 : Nat) := by decide +kernel
  have hInt17 : (824459995802 : Int) * 486893236013550652962490984441272050000000 ≤ (365092996908073981796726343163019461369441 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (365092996908073981796726343163019461369441 : Int) * 1099511627776 < ((824459995802 : Int)+1) * 486893236013550652962490984441272050000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G002082E2LogArgument / pow2z q11EdgeS005G002082E2LogK)) = N3.frac (824459995802) 1099511627776 := root129_rdn_cert (824459995802 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G002082E2LogDown = N3.frac (412229997901) (549755813888) := by simp only [q11EdgeS005G002082E2LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (824459995802 : Int) * 549755813888 = (412229997901 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G002082E2LogArgument / pow2z q11EdgeS005G002082E2LogK)) = q11EdgeS005G002082E2LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G002082E2LogUp_exact : rup (q11EdgeS005G002082E2LogArgument / pow2z q11EdgeS005G002082E2LogK) = q11EdgeS005G002082E2LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G002082E2LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G002082E2LogK]
  have hBridge8 : pow2z q11EdgeS005G002082E2LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082E2LogArgument = N3.frac (365092996908073981796726343163019461369441) (243446618006775326481245492220636025000000) := by simp only [q11EdgeS005G002082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (243446618006775326481245492220636025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (486893236013550652962490984441272050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (365092996908073981796726343163019461369441 : Int) * 1 * (486893236013550652962490984441272050000000 : Int) = (365092996908073981796726343163019461369441 : Int) * 243446618006775326481245492220636025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G002082E2LogArgument / pow2z q11EdgeS005G002082E2LogK) = N3.frac (365092996908073981796726343163019461369441) (486893236013550652962490984441272050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (486893236013550652962490984441272050000000 : Nat) := by decide +kernel
  have hInt17 : ((824459995803 : Int)-1) * 486893236013550652962490984441272050000000 < (365092996908073981796726343163019461369441 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (365092996908073981796726343163019461369441 : Int) * 1099511627776 ≤ (824459995803 : Int) * 486893236013550652962490984441272050000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G002082E2LogArgument / pow2z q11EdgeS005G002082E2LogK)) = N3.frac (824459995803) 1099511627776 := root129_rup_cert (824459995803 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G002082E2LogUp = N3.frac (824459995803) (1099511627776) := by simp only [q11EdgeS005G002082E2LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (824459995803 : Int) * 1099511627776 = (824459995803 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G002082E2LogArgument / pow2z q11EdgeS005G002082E2LogK)) = q11EdgeS005G002082E2LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G002082E2LogY_exact : logCoordinate q11EdgeS005G002082E2LogDown = q11EdgeS005G002082E2LogY := by
  have hBridge1 : q11EdgeS005G002082E2LogDown = N3.frac (412229997901) (549755813888) := by simp only [q11EdgeS005G002082E2LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((412229997901 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-137525815987 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G002082E2LogDown - (1 : Rat)) = N3.frac (-137525815987) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((412229997901 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (961985811789 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G002082E2LogDown + (1 : Rat)) = N3.frac (961985811789) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (961985811789 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (961985811789 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-137525815987 : Int) * 549755813888 * (961985811789 : Int) = (-137525815987 : Int) * 549755813888 * (961985811789 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G002082E2LogDown - (1 : Rat)) / (q11EdgeS005G002082E2LogDown + (1 : Rat))) = N3.frac (-137525815987) (961985811789) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G002082E2LogDown = ((q11EdgeS005G002082E2LogDown - (1 : Rat)) / (q11EdgeS005G002082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G002082E2LogDown = N3.frac (-137525815987) (961985811789) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G002082E2LogY = N3.frac (-137525815987) (961985811789) := by simp only [q11EdgeS005G002082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (961985811789 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (961985811789 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-137525815987 : Int) * 961985811789 = (-137525815987 : Int) * 961985811789 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G002082E2LogDown = q11EdgeS005G002082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G002082E2LogH0 : Rat := ((37586730207401559653929921559209994173259912658503965078648714774424684966399988159645763257562846887543020918832327380276 : Rat) / 37329257941224089960056726589062144840595765506125146507492115419667579910365981267973024341742495832359798156506892763055)
def q11EdgeS005G002082E2LogH1 : Rat := ((13613255468826492499985336548784309632517537461802111034551086207459666277741150386872966358061309 : Rat) / 40337782814149258174278367763814431173857718417571331758005156441989740029286235976240196051506455)
def q11EdgeS005G002082E2LogH2 : Rat := ((8847076988142174811716763770705464581630149213322717678097602073601262496 : Rat) / 43588777599689908574689610859130444343586386092292772575794458388343841855)
def q11EdgeS005G002082E2LogH3 : Rat := ((9572606380352891019511073638841389231138702183975 : Rat) / 65942497582100194752608255901461659706620763820957)
def q11EdgeS005G002082E2LogH4 : Rat := ((1149978208164751812027028 : Rat) / 10179583722916754645185731)
def q11EdgeS005G002082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G002082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G002082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G002082E2LogP1 : Rat := ((18913350062890184784169 : Rat) / 925416702083341331380521)
def q11EdgeS005G002082E2LogP2 : Rat := ((357714810601428156730500854486922009113020561 : Rat) / 856396072494807724059847479239761814371698231441)
def q11EdgeS005G002082E2LogP3 : Rat := ((6765585435585271766856651090283579767097622736312034841221444298809 : Rat) / 792523229085271064994356561075098988065207019859868592287171970697160761)
def q11EdgeS005G002082E2LogP4 : Rat := ((127959885723615617988718496443501808223983995527858326398638679618778666253627745208754721 : Rat) / 733414232984531966805061232069353294070140334864933304691002844399813455077931563204367200936481)
def q11EdgeS005G002082E2LogP5 : Rat := ((2420150112698166306606263963295856632703656662960255422587185933395407351824185248787288603550068147162644811849 : Rat) / 678713780749528908364667756164766269829013918293184481954402098539410543824836023054054988031681742406541784663761686601)
def q11EdgeS005G002082E2LogP6 : Rat := ((45773146286203551508066691739678420733518780648501331713779543023770441505843873391069998528891560885784764197035483186213009678818481 : Rat) / 628093068639745040546463811646418103937394979654004440497506752569686526949644889761590239315770445549776926270096422671527982772171466678099121)
theorem q11EdgeS005G002082E2LogH6_exact : hsum (q11EdgeS005G002082E2LogY ^ 2) 6 0 = q11EdgeS005G002082E2LogH6 := by
  have hBridge1 : q11EdgeS005G002082E2LogY = N3.frac (-137525815987) (961985811789) := by simp only [q11EdgeS005G002082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (961985811789 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (961985811789 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (925416702083341331380521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-137525815987 : Int) * (-137525815987 : Int) * (925416702083341331380521 : Int) = (18913350062890184784169 : Int) * 961985811789 * 961985811789 := by decide +kernel
  have hBridge6 : (q11EdgeS005G002082E2LogY * q11EdgeS005G002082E2LogY) = N3.frac (18913350062890184784169) (925416702083341331380521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082E2LogY ^ 2) = (q11EdgeS005G002082E2LogY * q11EdgeS005G002082E2LogY) := pow_two q11EdgeS005G002082E2LogY
  have hBridge8 : (q11EdgeS005G002082E2LogY ^ 2) = N3.frac (18913350062890184784169) (925416702083341331380521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082E2LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G002082E2LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G002082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G002082E2LogH5_exact : hsum (q11EdgeS005G002082E2LogY ^ 2) 5 1 = q11EdgeS005G002082E2LogH5 := by
  have hBridge1 : q11EdgeS005G002082E2LogY = N3.frac (-137525815987) (961985811789) := by simp only [q11EdgeS005G002082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (961985811789 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (961985811789 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (925416702083341331380521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-137525815987 : Int) * (-137525815987 : Int) * (925416702083341331380521 : Int) = (18913350062890184784169 : Int) * 961985811789 * 961985811789 := by decide +kernel
  have hBridge6 : (q11EdgeS005G002082E2LogY * q11EdgeS005G002082E2LogY) = N3.frac (18913350062890184784169) (925416702083341331380521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082E2LogY ^ 2) = (q11EdgeS005G002082E2LogY * q11EdgeS005G002082E2LogY) := pow_two q11EdgeS005G002082E2LogY
  have hBridge8 : (q11EdgeS005G002082E2LogY ^ 2) = N3.frac (18913350062890184784169) (925416702083341331380521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082E2LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G002082E2LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G002082E2LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G002082E2LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (925416702083341331380521 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (18913350062890184784169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 925416702083341331380521 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G002082E2LogY ^ 2) * q11EdgeS005G002082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G002082E2LogY ^ 2) * q11EdgeS005G002082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G002082E2LogY ^ 2) * q11EdgeS005G002082E2LogH6)) = q11EdgeS005G002082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G002082E2LogY ^ 2) 5 0 q11EdgeS005G002082E2LogH6 q11EdgeS005G002082E2LogH5 q11EdgeS005G002082E2LogH6_exact hBridge32
theorem q11EdgeS005G002082E2LogH4_exact : hsum (q11EdgeS005G002082E2LogY ^ 2) 4 2 = q11EdgeS005G002082E2LogH4 := by
  have hBridge1 : q11EdgeS005G002082E2LogY = N3.frac (-137525815987) (961985811789) := by simp only [q11EdgeS005G002082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (961985811789 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (961985811789 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (925416702083341331380521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-137525815987 : Int) * (-137525815987 : Int) * (925416702083341331380521 : Int) = (18913350062890184784169 : Int) * 961985811789 * 961985811789 := by decide +kernel
  have hBridge6 : (q11EdgeS005G002082E2LogY * q11EdgeS005G002082E2LogY) = N3.frac (18913350062890184784169) (925416702083341331380521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082E2LogY ^ 2) = (q11EdgeS005G002082E2LogY * q11EdgeS005G002082E2LogY) := pow_two q11EdgeS005G002082E2LogY
  have hBridge8 : (q11EdgeS005G002082E2LogY ^ 2) = N3.frac (18913350062890184784169) (925416702083341331380521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082E2LogH4 = N3.frac (1149978208164751812027028) (10179583722916754645185731) := by simp only [q11EdgeS005G002082E2LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G002082E2LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G002082E2LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (925416702083341331380521 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (10179583722916754645185731 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (18913350062890184784169 : Int) * (1 : Int) * (10179583722916754645185731 : Int) = (18913350062890184784169 : Int) * 925416702083341331380521 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G002082E2LogY ^ 2) * q11EdgeS005G002082E2LogH5) = N3.frac (18913350062890184784169) (10179583722916754645185731) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (10179583722916754645185731 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (10179583722916754645185731 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 10179583722916754645185731 + (18913350062890184784169 : Int) * 9) * (10179583722916754645185731 : Int) = (1149978208164751812027028 : Int) * 9 * 10179583722916754645185731 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G002082E2LogY ^ 2) * q11EdgeS005G002082E2LogH5)) = N3.frac (1149978208164751812027028) (10179583722916754645185731) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10179583722916754645185731 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (10179583722916754645185731 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1149978208164751812027028 : Int) * 10179583722916754645185731 = (1149978208164751812027028 : Int) * 10179583722916754645185731 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G002082E2LogY ^ 2) * q11EdgeS005G002082E2LogH5)) = q11EdgeS005G002082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G002082E2LogY ^ 2) 4 1 q11EdgeS005G002082E2LogH5 q11EdgeS005G002082E2LogH4 q11EdgeS005G002082E2LogH5_exact hBridge32
theorem q11EdgeS005G002082E2LogH3_exact : hsum (q11EdgeS005G002082E2LogY ^ 2) 3 3 = q11EdgeS005G002082E2LogH3 := by
  have hBridge1 : q11EdgeS005G002082E2LogY = N3.frac (-137525815987) (961985811789) := by simp only [q11EdgeS005G002082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (961985811789 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (961985811789 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (925416702083341331380521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-137525815987 : Int) * (-137525815987 : Int) * (925416702083341331380521 : Int) = (18913350062890184784169 : Int) * 961985811789 * 961985811789 := by decide +kernel
  have hBridge6 : (q11EdgeS005G002082E2LogY * q11EdgeS005G002082E2LogY) = N3.frac (18913350062890184784169) (925416702083341331380521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082E2LogY ^ 2) = (q11EdgeS005G002082E2LogY * q11EdgeS005G002082E2LogY) := pow_two q11EdgeS005G002082E2LogY
  have hBridge8 : (q11EdgeS005G002082E2LogY ^ 2) = N3.frac (18913350062890184784169) (925416702083341331380521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082E2LogH3 = N3.frac (9572606380352891019511073638841389231138702183975) (65942497582100194752608255901461659706620763820957) := by simp only [q11EdgeS005G002082E2LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G002082E2LogH4 = N3.frac (1149978208164751812027028) (10179583722916754645185731) := by simp only [q11EdgeS005G002082E2LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (925416702083341331380521 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (10179583722916754645185731 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9420356797442884964658322271637379958088680545851 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (18913350062890184784169 : Int) * (1149978208164751812027028 : Int) * (9420356797442884964658322271637379958088680545851 : Int) = (21749940415715150693250195314858467578574519732 : Int) * 925416702083341331380521 * 10179583722916754645185731 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G002082E2LogY ^ 2) * q11EdgeS005G002082E2LogH4) = N3.frac (21749940415715150693250195314858467578574519732) (9420356797442884964658322271637379958088680545851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (9420356797442884964658322271637379958088680545851 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (65942497582100194752608255901461659706620763820957 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 9420356797442884964658322271637379958088680545851 + (21749940415715150693250195314858467578574519732 : Int) * 7) * (65942497582100194752608255901461659706620763820957 : Int) = (9572606380352891019511073638841389231138702183975 : Int) * 7 * 9420356797442884964658322271637379958088680545851 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G002082E2LogY ^ 2) * q11EdgeS005G002082E2LogH4)) = N3.frac (9572606380352891019511073638841389231138702183975) (65942497582100194752608255901461659706620763820957) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (65942497582100194752608255901461659706620763820957 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (65942497582100194752608255901461659706620763820957 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (9572606380352891019511073638841389231138702183975 : Int) * 65942497582100194752608255901461659706620763820957 = (9572606380352891019511073638841389231138702183975 : Int) * 65942497582100194752608255901461659706620763820957 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G002082E2LogY ^ 2) * q11EdgeS005G002082E2LogH4)) = q11EdgeS005G002082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G002082E2LogY ^ 2) 3 2 q11EdgeS005G002082E2LogH4 q11EdgeS005G002082E2LogH3 q11EdgeS005G002082E2LogH4_exact hBridge32
theorem q11EdgeS005G002082E2LogH2_exact : hsum (q11EdgeS005G002082E2LogY ^ 2) 2 4 = q11EdgeS005G002082E2LogH2 := by
  have hBridge1 : q11EdgeS005G002082E2LogY = N3.frac (-137525815987) (961985811789) := by simp only [q11EdgeS005G002082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (961985811789 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (961985811789 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (925416702083341331380521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-137525815987 : Int) * (-137525815987 : Int) * (925416702083341331380521 : Int) = (18913350062890184784169 : Int) * 961985811789 * 961985811789 := by decide +kernel
  have hBridge6 : (q11EdgeS005G002082E2LogY * q11EdgeS005G002082E2LogY) = N3.frac (18913350062890184784169) (925416702083341331380521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082E2LogY ^ 2) = (q11EdgeS005G002082E2LogY * q11EdgeS005G002082E2LogY) := pow_two q11EdgeS005G002082E2LogY
  have hBridge8 : (q11EdgeS005G002082E2LogY ^ 2) = N3.frac (18913350062890184784169) (925416702083341331380521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082E2LogH2 = N3.frac (8847076988142174811716763770705464581630149213322717678097602073601262496) (43588777599689908574689610859130444343586386092292772575794458388343841855) := by simp only [q11EdgeS005G002082E2LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G002082E2LogH3 = N3.frac (9572606380352891019511073638841389231138702183975) (65942497582100194752608255901461659706620763820957) := by simp only [q11EdgeS005G002082E2LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (925416702083341331380521 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (65942497582100194752608255901461659706620763820957 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (8717755519937981714937922171826088868717277218458554515158891677668768371 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (18913350062890184784169 : Int) * (9572606380352891019511073638841389231138702183975 : Int) * (8717755519937981714937922171826088868717277218458554515158891677668768371 : Int) = (25864293640838619355768319775875142582574398972832632587742079186498825 : Int) * 925416702083341331380521 * 65942497582100194752608255901461659706620763820957 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G002082E2LogY ^ 2) * q11EdgeS005G002082E2LogH3) = N3.frac (25864293640838619355768319775875142582574398972832632587742079186498825) (8717755519937981714937922171826088868717277218458554515158891677668768371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (8717755519937981714937922171826088868717277218458554515158891677668768371 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (43588777599689908574689610859130444343586386092292772575794458388343841855 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 8717755519937981714937922171826088868717277218458554515158891677668768371 + (25864293640838619355768319775875142582574398972832632587742079186498825 : Int) * 5) * (43588777599689908574689610859130444343586386092292772575794458388343841855 : Int) = (8847076988142174811716763770705464581630149213322717678097602073601262496 : Int) * 5 * 8717755519937981714937922171826088868717277218458554515158891677668768371 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G002082E2LogY ^ 2) * q11EdgeS005G002082E2LogH3)) = N3.frac (8847076988142174811716763770705464581630149213322717678097602073601262496) (43588777599689908574689610859130444343586386092292772575794458388343841855) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (43588777599689908574689610859130444343586386092292772575794458388343841855 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (43588777599689908574689610859130444343586386092292772575794458388343841855 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8847076988142174811716763770705464581630149213322717678097602073601262496 : Int) * 43588777599689908574689610859130444343586386092292772575794458388343841855 = (8847076988142174811716763770705464581630149213322717678097602073601262496 : Int) * 43588777599689908574689610859130444343586386092292772575794458388343841855 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G002082E2LogY ^ 2) * q11EdgeS005G002082E2LogH3)) = q11EdgeS005G002082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G002082E2LogY ^ 2) 2 3 q11EdgeS005G002082E2LogH3 q11EdgeS005G002082E2LogH2 q11EdgeS005G002082E2LogH3_exact hBridge32
theorem q11EdgeS005G002082E2LogH1_exact : hsum (q11EdgeS005G002082E2LogY ^ 2) 1 5 = q11EdgeS005G002082E2LogH1 := by
  have hBridge1 : q11EdgeS005G002082E2LogY = N3.frac (-137525815987) (961985811789) := by simp only [q11EdgeS005G002082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (961985811789 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (961985811789 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (925416702083341331380521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-137525815987 : Int) * (-137525815987 : Int) * (925416702083341331380521 : Int) = (18913350062890184784169 : Int) * 961985811789 * 961985811789 := by decide +kernel
  have hBridge6 : (q11EdgeS005G002082E2LogY * q11EdgeS005G002082E2LogY) = N3.frac (18913350062890184784169) (925416702083341331380521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082E2LogY ^ 2) = (q11EdgeS005G002082E2LogY * q11EdgeS005G002082E2LogY) := pow_two q11EdgeS005G002082E2LogY
  have hBridge8 : (q11EdgeS005G002082E2LogY ^ 2) = N3.frac (18913350062890184784169) (925416702083341331380521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082E2LogH1 = N3.frac (13613255468826492499985336548784309632517537461802111034551086207459666277741150386872966358061309) (40337782814149258174278367763814431173857718417571331758005156441989740029286235976240196051506455) := by simp only [q11EdgeS005G002082E2LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G002082E2LogH2 = N3.frac (8847076988142174811716763770705464581630149213322717678097602073601262496) (43588777599689908574689610859130444343586386092292772575794458388343841855) := by simp only [q11EdgeS005G002082E2LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (925416702083341331380521 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (43588777599689908574689610859130444343586386092292772575794458388343841855 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (40337782814149258174278367763814431173857718417571331758005156441989740029286235976240196051506455 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (18913350062890184784169 : Int) * (8847076988142174811716763770705464581630149213322717678097602073601262496 : Int) * (40337782814149258174278367763814431173857718417571331758005156441989740029286235976240196051506455 : Int) = (167327864110073108559213960846165907898297989278333781882700726796419601312405061459567674225824 : Int) * 925416702083341331380521 * 43588777599689908574689610859130444343586386092292772575794458388343841855 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G002082E2LogY ^ 2) * q11EdgeS005G002082E2LogH2) = N3.frac (167327864110073108559213960846165907898297989278333781882700726796419601312405061459567674225824) (40337782814149258174278367763814431173857718417571331758005156441989740029286235976240196051506455) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (40337782814149258174278367763814431173857718417571331758005156441989740029286235976240196051506455 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (40337782814149258174278367763814431173857718417571331758005156441989740029286235976240196051506455 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 40337782814149258174278367763814431173857718417571331758005156441989740029286235976240196051506455 + (167327864110073108559213960846165907898297989278333781882700726796419601312405061459567674225824 : Int) * 3) * (40337782814149258174278367763814431173857718417571331758005156441989740029286235976240196051506455 : Int) = (13613255468826492499985336548784309632517537461802111034551086207459666277741150386872966358061309 : Int) * 3 * 40337782814149258174278367763814431173857718417571331758005156441989740029286235976240196051506455 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G002082E2LogY ^ 2) * q11EdgeS005G002082E2LogH2)) = N3.frac (13613255468826492499985336548784309632517537461802111034551086207459666277741150386872966358061309) (40337782814149258174278367763814431173857718417571331758005156441989740029286235976240196051506455) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (40337782814149258174278367763814431173857718417571331758005156441989740029286235976240196051506455 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (40337782814149258174278367763814431173857718417571331758005156441989740029286235976240196051506455 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (13613255468826492499985336548784309632517537461802111034551086207459666277741150386872966358061309 : Int) * 40337782814149258174278367763814431173857718417571331758005156441989740029286235976240196051506455 = (13613255468826492499985336548784309632517537461802111034551086207459666277741150386872966358061309 : Int) * 40337782814149258174278367763814431173857718417571331758005156441989740029286235976240196051506455 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G002082E2LogY ^ 2) * q11EdgeS005G002082E2LogH2)) = q11EdgeS005G002082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G002082E2LogY ^ 2) 1 4 q11EdgeS005G002082E2LogH2 q11EdgeS005G002082E2LogH1 q11EdgeS005G002082E2LogH2_exact hBridge32
theorem q11EdgeS005G002082E2LogH0_exact : hsum (q11EdgeS005G002082E2LogY ^ 2) 0 6 = q11EdgeS005G002082E2LogH0 := by
  have hBridge1 : q11EdgeS005G002082E2LogY = N3.frac (-137525815987) (961985811789) := by simp only [q11EdgeS005G002082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (961985811789 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (961985811789 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (925416702083341331380521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-137525815987 : Int) * (-137525815987 : Int) * (925416702083341331380521 : Int) = (18913350062890184784169 : Int) * 961985811789 * 961985811789 := by decide +kernel
  have hBridge6 : (q11EdgeS005G002082E2LogY * q11EdgeS005G002082E2LogY) = N3.frac (18913350062890184784169) (925416702083341331380521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082E2LogY ^ 2) = (q11EdgeS005G002082E2LogY * q11EdgeS005G002082E2LogY) := pow_two q11EdgeS005G002082E2LogY
  have hBridge8 : (q11EdgeS005G002082E2LogY ^ 2) = N3.frac (18913350062890184784169) (925416702083341331380521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082E2LogH0 = N3.frac (37586730207401559653929921559209994173259912658503965078648714774424684966399988159645763257562846887543020918832327380276) (37329257941224089960056726589062144840595765506125146507492115419667579910365981267973024341742495832359798156506892763055) := by simp only [q11EdgeS005G002082E2LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G002082E2LogH1 = N3.frac (13613255468826492499985336548784309632517537461802111034551086207459666277741150386872966358061309) (40337782814149258174278367763814431173857718417571331758005156441989740029286235976240196051506455) := by simp only [q11EdgeS005G002082E2LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (925416702083341331380521 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (40337782814149258174278367763814431173857718417571331758005156441989740029286235976240196051506455 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (37329257941224089960056726589062144840595765506125146507492115419667579910365981267973024341742495832359798156506892763055 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (18913350062890184784169 : Int) * (13613255468826492499985336548784309632517537461802111034551086207459666277741150386872966358061309 : Int) * (37329257941224089960056726589062144840595765506125146507492115419667579910365981267973024341742495832359798156506892763055 : Int) = (257472266177469693873194970147849332664147152378818571156599354757105056034006891672738915820351055183222762325434617221 : Int) * 925416702083341331380521 * 40337782814149258174278367763814431173857718417571331758005156441989740029286235976240196051506455 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G002082E2LogY ^ 2) * q11EdgeS005G002082E2LogH1) = N3.frac (257472266177469693873194970147849332664147152378818571156599354757105056034006891672738915820351055183222762325434617221) (37329257941224089960056726589062144840595765506125146507492115419667579910365981267973024341742495832359798156506892763055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (37329257941224089960056726589062144840595765506125146507492115419667579910365981267973024341742495832359798156506892763055 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (37329257941224089960056726589062144840595765506125146507492115419667579910365981267973024341742495832359798156506892763055 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 37329257941224089960056726589062144840595765506125146507492115419667579910365981267973024341742495832359798156506892763055 + (257472266177469693873194970147849332664147152378818571156599354757105056034006891672738915820351055183222762325434617221 : Int) * 1) * (37329257941224089960056726589062144840595765506125146507492115419667579910365981267973024341742495832359798156506892763055 : Int) = (37586730207401559653929921559209994173259912658503965078648714774424684966399988159645763257562846887543020918832327380276 : Int) * 1 * 37329257941224089960056726589062144840595765506125146507492115419667579910365981267973024341742495832359798156506892763055 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G002082E2LogY ^ 2) * q11EdgeS005G002082E2LogH1)) = N3.frac (37586730207401559653929921559209994173259912658503965078648714774424684966399988159645763257562846887543020918832327380276) (37329257941224089960056726589062144840595765506125146507492115419667579910365981267973024341742495832359798156506892763055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (37329257941224089960056726589062144840595765506125146507492115419667579910365981267973024341742495832359798156506892763055 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (37329257941224089960056726589062144840595765506125146507492115419667579910365981267973024341742495832359798156506892763055 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (37586730207401559653929921559209994173259912658503965078648714774424684966399988159645763257562846887543020918832327380276 : Int) * 37329257941224089960056726589062144840595765506125146507492115419667579910365981267973024341742495832359798156506892763055 = (37586730207401559653929921559209994173259912658503965078648714774424684966399988159645763257562846887543020918832327380276 : Int) * 37329257941224089960056726589062144840595765506125146507492115419667579910365981267973024341742495832359798156506892763055 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G002082E2LogY ^ 2) * q11EdgeS005G002082E2LogH1)) = q11EdgeS005G002082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G002082E2LogY ^ 2) 0 5 q11EdgeS005G002082E2LogH1 q11EdgeS005G002082E2LogH0 q11EdgeS005G002082E2LogH1_exact hBridge32
theorem q11EdgeS005G002082E2LogP0_exact : (q11EdgeS005G002082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G002082E2LogP0 := by
  have hBridge1 : q11EdgeS005G002082E2LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G002082E2LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G002082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G002082E2LogP1_exact : (q11EdgeS005G002082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G002082E2LogP1 := by
  have hBridge1 : q11EdgeS005G002082E2LogP1 = N3.frac (18913350062890184784169) (925416702083341331380521) := by simp only [q11EdgeS005G002082E2LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G002082E2LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G002082E2LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G002082E2LogY = N3.frac (-137525815987) (961985811789) := by simp only [q11EdgeS005G002082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (961985811789 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (961985811789 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (925416702083341331380521 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-137525815987 : Int) * (-137525815987 : Int) * (925416702083341331380521 : Int) = (18913350062890184784169 : Int) * 961985811789 * 961985811789 := by decide +kernel
  have hBridge8 : (q11EdgeS005G002082E2LogY * q11EdgeS005G002082E2LogY) = N3.frac (18913350062890184784169) (925416702083341331380521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082E2LogY ^ 2) = (q11EdgeS005G002082E2LogY * q11EdgeS005G002082E2LogY) := pow_two q11EdgeS005G002082E2LogY
  have hBridge10 : (q11EdgeS005G002082E2LogY ^ 2) = N3.frac (18913350062890184784169) (925416702083341331380521) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (925416702083341331380521 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (925416702083341331380521 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (18913350062890184784169 : Int) * (925416702083341331380521 : Int) = (18913350062890184784169 : Int) * 1 * 925416702083341331380521 := by decide +kernel
  have hBridge15 : (q11EdgeS005G002082E2LogP0 * (q11EdgeS005G002082E2LogY ^ 2)) = N3.frac (18913350062890184784169) (925416702083341331380521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (925416702083341331380521 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (925416702083341331380521 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (18913350062890184784169 : Int) * 925416702083341331380521 = (18913350062890184784169 : Int) * 925416702083341331380521 := by decide +kernel
  have hBridge19 : (q11EdgeS005G002082E2LogP0 * (q11EdgeS005G002082E2LogY ^ 2)) = q11EdgeS005G002082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082E2LogY ^ 2) 0 q11EdgeS005G002082E2LogP0 q11EdgeS005G002082E2LogP1 q11EdgeS005G002082E2LogP0_exact hBridge19
theorem q11EdgeS005G002082E2LogP2_exact : (q11EdgeS005G002082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G002082E2LogP2 := by
  have hBridge1 : q11EdgeS005G002082E2LogP2 = N3.frac (357714810601428156730500854486922009113020561) (856396072494807724059847479239761814371698231441) := by simp only [q11EdgeS005G002082E2LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G002082E2LogP1 = N3.frac (18913350062890184784169) (925416702083341331380521) := by simp only [q11EdgeS005G002082E2LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G002082E2LogY = N3.frac (-137525815987) (961985811789) := by simp only [q11EdgeS005G002082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (961985811789 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (961985811789 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (925416702083341331380521 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-137525815987 : Int) * (-137525815987 : Int) * (925416702083341331380521 : Int) = (18913350062890184784169 : Int) * 961985811789 * 961985811789 := by decide +kernel
  have hBridge8 : (q11EdgeS005G002082E2LogY * q11EdgeS005G002082E2LogY) = N3.frac (18913350062890184784169) (925416702083341331380521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082E2LogY ^ 2) = (q11EdgeS005G002082E2LogY * q11EdgeS005G002082E2LogY) := pow_two q11EdgeS005G002082E2LogY
  have hBridge10 : (q11EdgeS005G002082E2LogY ^ 2) = N3.frac (18913350062890184784169) (925416702083341331380521) := hBridge9.trans hBridge8
  have hInt11 : (925416702083341331380521 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (925416702083341331380521 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (856396072494807724059847479239761814371698231441 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (18913350062890184784169 : Int) * (18913350062890184784169 : Int) * (856396072494807724059847479239761814371698231441 : Int) = (357714810601428156730500854486922009113020561 : Int) * 925416702083341331380521 * 925416702083341331380521 := by decide +kernel
  have hBridge15 : (q11EdgeS005G002082E2LogP1 * (q11EdgeS005G002082E2LogY ^ 2)) = N3.frac (357714810601428156730500854486922009113020561) (856396072494807724059847479239761814371698231441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (856396072494807724059847479239761814371698231441 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (856396072494807724059847479239761814371698231441 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (357714810601428156730500854486922009113020561 : Int) * 856396072494807724059847479239761814371698231441 = (357714810601428156730500854486922009113020561 : Int) * 856396072494807724059847479239761814371698231441 := by decide +kernel
  have hBridge19 : (q11EdgeS005G002082E2LogP1 * (q11EdgeS005G002082E2LogY ^ 2)) = q11EdgeS005G002082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082E2LogY ^ 2) 1 q11EdgeS005G002082E2LogP1 q11EdgeS005G002082E2LogP2 q11EdgeS005G002082E2LogP1_exact hBridge19
theorem q11EdgeS005G002082E2LogP3_exact : (q11EdgeS005G002082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G002082E2LogP3 := by
  have hBridge1 : q11EdgeS005G002082E2LogP3 = N3.frac (6765585435585271766856651090283579767097622736312034841221444298809) (792523229085271064994356561075098988065207019859868592287171970697160761) := by simp only [q11EdgeS005G002082E2LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G002082E2LogP2 = N3.frac (357714810601428156730500854486922009113020561) (856396072494807724059847479239761814371698231441) := by simp only [q11EdgeS005G002082E2LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G002082E2LogY = N3.frac (-137525815987) (961985811789) := by simp only [q11EdgeS005G002082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (961985811789 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (961985811789 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (925416702083341331380521 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-137525815987 : Int) * (-137525815987 : Int) * (925416702083341331380521 : Int) = (18913350062890184784169 : Int) * 961985811789 * 961985811789 := by decide +kernel
  have hBridge8 : (q11EdgeS005G002082E2LogY * q11EdgeS005G002082E2LogY) = N3.frac (18913350062890184784169) (925416702083341331380521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082E2LogY ^ 2) = (q11EdgeS005G002082E2LogY * q11EdgeS005G002082E2LogY) := pow_two q11EdgeS005G002082E2LogY
  have hBridge10 : (q11EdgeS005G002082E2LogY ^ 2) = N3.frac (18913350062890184784169) (925416702083341331380521) := hBridge9.trans hBridge8
  have hInt11 : (856396072494807724059847479239761814371698231441 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (925416702083341331380521 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (792523229085271064994356561075098988065207019859868592287171970697160761 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (357714810601428156730500854486922009113020561 : Int) * (18913350062890184784169 : Int) * (792523229085271064994356561075098988065207019859868592287171970697160761 : Int) = (6765585435585271766856651090283579767097622736312034841221444298809 : Int) * 856396072494807724059847479239761814371698231441 * 925416702083341331380521 := by decide +kernel
  have hBridge15 : (q11EdgeS005G002082E2LogP2 * (q11EdgeS005G002082E2LogY ^ 2)) = N3.frac (6765585435585271766856651090283579767097622736312034841221444298809) (792523229085271064994356561075098988065207019859868592287171970697160761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (792523229085271064994356561075098988065207019859868592287171970697160761 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (792523229085271064994356561075098988065207019859868592287171970697160761 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (6765585435585271766856651090283579767097622736312034841221444298809 : Int) * 792523229085271064994356561075098988065207019859868592287171970697160761 = (6765585435585271766856651090283579767097622736312034841221444298809 : Int) * 792523229085271064994356561075098988065207019859868592287171970697160761 := by decide +kernel
  have hBridge19 : (q11EdgeS005G002082E2LogP2 * (q11EdgeS005G002082E2LogY ^ 2)) = q11EdgeS005G002082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082E2LogY ^ 2) 2 q11EdgeS005G002082E2LogP2 q11EdgeS005G002082E2LogP3 q11EdgeS005G002082E2LogP2_exact hBridge19
theorem q11EdgeS005G002082E2LogP4_exact : (q11EdgeS005G002082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G002082E2LogP4 := by
  have hBridge1 : q11EdgeS005G002082E2LogP4 = N3.frac (127959885723615617988718496443501808223983995527858326398638679618778666253627745208754721) (733414232984531966805061232069353294070140334864933304691002844399813455077931563204367200936481) := by simp only [q11EdgeS005G002082E2LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G002082E2LogP3 = N3.frac (6765585435585271766856651090283579767097622736312034841221444298809) (792523229085271064994356561075098988065207019859868592287171970697160761) := by simp only [q11EdgeS005G002082E2LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G002082E2LogY = N3.frac (-137525815987) (961985811789) := by simp only [q11EdgeS005G002082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (961985811789 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (961985811789 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (925416702083341331380521 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-137525815987 : Int) * (-137525815987 : Int) * (925416702083341331380521 : Int) = (18913350062890184784169 : Int) * 961985811789 * 961985811789 := by decide +kernel
  have hBridge8 : (q11EdgeS005G002082E2LogY * q11EdgeS005G002082E2LogY) = N3.frac (18913350062890184784169) (925416702083341331380521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082E2LogY ^ 2) = (q11EdgeS005G002082E2LogY * q11EdgeS005G002082E2LogY) := pow_two q11EdgeS005G002082E2LogY
  have hBridge10 : (q11EdgeS005G002082E2LogY ^ 2) = N3.frac (18913350062890184784169) (925416702083341331380521) := hBridge9.trans hBridge8
  have hInt11 : (792523229085271064994356561075098988065207019859868592287171970697160761 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (925416702083341331380521 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (733414232984531966805061232069353294070140334864933304691002844399813455077931563204367200936481 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (6765585435585271766856651090283579767097622736312034841221444298809 : Int) * (18913350062890184784169 : Int) * (733414232984531966805061232069353294070140334864933304691002844399813455077931563204367200936481 : Int) = (127959885723615617988718496443501808223983995527858326398638679618778666253627745208754721 : Int) * 792523229085271064994356561075098988065207019859868592287171970697160761 * 925416702083341331380521 := by decide +kernel
  have hBridge15 : (q11EdgeS005G002082E2LogP3 * (q11EdgeS005G002082E2LogY ^ 2)) = N3.frac (127959885723615617988718496443501808223983995527858326398638679618778666253627745208754721) (733414232984531966805061232069353294070140334864933304691002844399813455077931563204367200936481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (733414232984531966805061232069353294070140334864933304691002844399813455077931563204367200936481 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (733414232984531966805061232069353294070140334864933304691002844399813455077931563204367200936481 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (127959885723615617988718496443501808223983995527858326398638679618778666253627745208754721 : Int) * 733414232984531966805061232069353294070140334864933304691002844399813455077931563204367200936481 = (127959885723615617988718496443501808223983995527858326398638679618778666253627745208754721 : Int) * 733414232984531966805061232069353294070140334864933304691002844399813455077931563204367200936481 := by decide +kernel
  have hBridge19 : (q11EdgeS005G002082E2LogP3 * (q11EdgeS005G002082E2LogY ^ 2)) = q11EdgeS005G002082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082E2LogY ^ 2) 3 q11EdgeS005G002082E2LogP3 q11EdgeS005G002082E2LogP4 q11EdgeS005G002082E2LogP3_exact hBridge19
theorem q11EdgeS005G002082E2LogP5_exact : (q11EdgeS005G002082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G002082E2LogP5 := by
  have hBridge1 : q11EdgeS005G002082E2LogP5 = N3.frac (2420150112698166306606263963295856632703656662960255422587185933395407351824185248787288603550068147162644811849) (678713780749528908364667756164766269829013918293184481954402098539410543824836023054054988031681742406541784663761686601) := by simp only [q11EdgeS005G002082E2LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G002082E2LogP4 = N3.frac (127959885723615617988718496443501808223983995527858326398638679618778666253627745208754721) (733414232984531966805061232069353294070140334864933304691002844399813455077931563204367200936481) := by simp only [q11EdgeS005G002082E2LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G002082E2LogY = N3.frac (-137525815987) (961985811789) := by simp only [q11EdgeS005G002082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (961985811789 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (961985811789 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (925416702083341331380521 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-137525815987 : Int) * (-137525815987 : Int) * (925416702083341331380521 : Int) = (18913350062890184784169 : Int) * 961985811789 * 961985811789 := by decide +kernel
  have hBridge8 : (q11EdgeS005G002082E2LogY * q11EdgeS005G002082E2LogY) = N3.frac (18913350062890184784169) (925416702083341331380521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082E2LogY ^ 2) = (q11EdgeS005G002082E2LogY * q11EdgeS005G002082E2LogY) := pow_two q11EdgeS005G002082E2LogY
  have hBridge10 : (q11EdgeS005G002082E2LogY ^ 2) = N3.frac (18913350062890184784169) (925416702083341331380521) := hBridge9.trans hBridge8
  have hInt11 : (733414232984531966805061232069353294070140334864933304691002844399813455077931563204367200936481 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (925416702083341331380521 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (678713780749528908364667756164766269829013918293184481954402098539410543824836023054054988031681742406541784663761686601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (127959885723615617988718496443501808223983995527858326398638679618778666253627745208754721 : Int) * (18913350062890184784169 : Int) * (678713780749528908364667756164766269829013918293184481954402098539410543824836023054054988031681742406541784663761686601 : Int) = (2420150112698166306606263963295856632703656662960255422587185933395407351824185248787288603550068147162644811849 : Int) * 733414232984531966805061232069353294070140334864933304691002844399813455077931563204367200936481 * 925416702083341331380521 := by decide +kernel
  have hBridge15 : (q11EdgeS005G002082E2LogP4 * (q11EdgeS005G002082E2LogY ^ 2)) = N3.frac (2420150112698166306606263963295856632703656662960255422587185933395407351824185248787288603550068147162644811849) (678713780749528908364667756164766269829013918293184481954402098539410543824836023054054988031681742406541784663761686601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (678713780749528908364667756164766269829013918293184481954402098539410543824836023054054988031681742406541784663761686601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (678713780749528908364667756164766269829013918293184481954402098539410543824836023054054988031681742406541784663761686601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2420150112698166306606263963295856632703656662960255422587185933395407351824185248787288603550068147162644811849 : Int) * 678713780749528908364667756164766269829013918293184481954402098539410543824836023054054988031681742406541784663761686601 = (2420150112698166306606263963295856632703656662960255422587185933395407351824185248787288603550068147162644811849 : Int) * 678713780749528908364667756164766269829013918293184481954402098539410543824836023054054988031681742406541784663761686601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G002082E2LogP4 * (q11EdgeS005G002082E2LogY ^ 2)) = q11EdgeS005G002082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082E2LogY ^ 2) 4 q11EdgeS005G002082E2LogP4 q11EdgeS005G002082E2LogP5 q11EdgeS005G002082E2LogP4_exact hBridge19
theorem q11EdgeS005G002082E2LogP6_exact : (q11EdgeS005G002082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G002082E2LogP6 := by
  have hBridge1 : q11EdgeS005G002082E2LogP6 = N3.frac (45773146286203551508066691739678420733518780648501331713779543023770441505843873391069998528891560885784764197035483186213009678818481) (628093068639745040546463811646418103937394979654004440497506752569686526949644889761590239315770445549776926270096422671527982772171466678099121) := by simp only [q11EdgeS005G002082E2LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G002082E2LogP5 = N3.frac (2420150112698166306606263963295856632703656662960255422587185933395407351824185248787288603550068147162644811849) (678713780749528908364667756164766269829013918293184481954402098539410543824836023054054988031681742406541784663761686601) := by simp only [q11EdgeS005G002082E2LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G002082E2LogY = N3.frac (-137525815987) (961985811789) := by simp only [q11EdgeS005G002082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (961985811789 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (961985811789 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (925416702083341331380521 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-137525815987 : Int) * (-137525815987 : Int) * (925416702083341331380521 : Int) = (18913350062890184784169 : Int) * 961985811789 * 961985811789 := by decide +kernel
  have hBridge8 : (q11EdgeS005G002082E2LogY * q11EdgeS005G002082E2LogY) = N3.frac (18913350062890184784169) (925416702083341331380521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082E2LogY ^ 2) = (q11EdgeS005G002082E2LogY * q11EdgeS005G002082E2LogY) := pow_two q11EdgeS005G002082E2LogY
  have hBridge10 : (q11EdgeS005G002082E2LogY ^ 2) = N3.frac (18913350062890184784169) (925416702083341331380521) := hBridge9.trans hBridge8
  have hInt11 : (678713780749528908364667756164766269829013918293184481954402098539410543824836023054054988031681742406541784663761686601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (925416702083341331380521 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (628093068639745040546463811646418103937394979654004440497506752569686526949644889761590239315770445549776926270096422671527982772171466678099121 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2420150112698166306606263963295856632703656662960255422587185933395407351824185248787288603550068147162644811849 : Int) * (18913350062890184784169 : Int) * (628093068639745040546463811646418103937394979654004440497506752569686526949644889761590239315770445549776926270096422671527982772171466678099121 : Int) = (45773146286203551508066691739678420733518780648501331713779543023770441505843873391069998528891560885784764197035483186213009678818481 : Int) * 678713780749528908364667756164766269829013918293184481954402098539410543824836023054054988031681742406541784663761686601 * 925416702083341331380521 := by decide +kernel
  have hBridge15 : (q11EdgeS005G002082E2LogP5 * (q11EdgeS005G002082E2LogY ^ 2)) = N3.frac (45773146286203551508066691739678420733518780648501331713779543023770441505843873391069998528891560885784764197035483186213009678818481) (628093068639745040546463811646418103937394979654004440497506752569686526949644889761590239315770445549776926270096422671527982772171466678099121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (628093068639745040546463811646418103937394979654004440497506752569686526949644889761590239315770445549776926270096422671527982772171466678099121 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (628093068639745040546463811646418103937394979654004440497506752569686526949644889761590239315770445549776926270096422671527982772171466678099121 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (45773146286203551508066691739678420733518780648501331713779543023770441505843873391069998528891560885784764197035483186213009678818481 : Int) * 628093068639745040546463811646418103937394979654004440497506752569686526949644889761590239315770445549776926270096422671527982772171466678099121 = (45773146286203551508066691739678420733518780648501331713779543023770441505843873391069998528891560885784764197035483186213009678818481 : Int) * 628093068639745040546463811646418103937394979654004440497506752569686526949644889761590239315770445549776926270096422671527982772171466678099121 := by decide +kernel
  have hBridge19 : (q11EdgeS005G002082E2LogP5 * (q11EdgeS005G002082E2LogY ^ 2)) = q11EdgeS005G002082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082E2LogY ^ 2) 5 q11EdgeS005G002082E2LogP5 q11EdgeS005G002082E2LogP6 q11EdgeS005G002082E2LogP5_exact hBridge19
def q11EdgeS005G002082E2LogPositive : QI := ⟨((445581943225 : Rat) / 1099511627776), ((222790971637 : Rat) / 549755813888)⟩
theorem q11EdgeS005G002082E2LogPositive_exact : logPos q11EdgeS005G002082E2LogArgument q11EdgeS005G002082E2LogK = q11EdgeS005G002082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G002082E2LogArgument q11EdgeS005G002082E2LogK q11EdgeS005G002082E2LogDown q11EdgeS005G002082E2LogUp q11EdgeS005G002082E2LogY q11EdgeS005G002082E2LogH0 q11EdgeS005G002082E2LogP6 q11EdgeS005G002082E2LogPositive
    q11EdgeS005G002082E2LogDown_exact q11EdgeS005G002082E2LogUp_exact q11EdgeS005G002082E2LogY_exact q11EdgeS005G002082E2LogH0_exact q11EdgeS005G002082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G002082E2LogDown = N3.frac (412229997901) (549755813888) := by simp only [q11EdgeS005G002082E2LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G002082E2LogUp = N3.frac (824459995803) (1099511627776) := by simp only [q11EdgeS005G002082E2LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G002082E2LogY = N3.frac (-137525815987) (961985811789) := by simp only [q11EdgeS005G002082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G002082E2LogH0 = N3.frac (37586730207401559653929921559209994173259912658503965078648714774424684966399988159645763257562846887543020918832327380276) (37329257941224089960056726589062144840595765506125146507492115419667579910365981267973024341742495832359798156506892763055) := by simp only [q11EdgeS005G002082E2LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G002082E2LogP6 = N3.frac (45773146286203551508066691739678420733518780648501331713779543023770441505843873391069998528891560885784764197035483186213009678818481) (628093068639745040546463811646418103937394979654004440497506752569686526949644889761590239315770445549776926270096422671527982772171466678099121) := by simp only [q11EdgeS005G002082E2LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (412229997901 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G002082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (961985811789 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-137525815987 : Int) * 1 < (0 : Int) * 961985811789 := by decide +kernel
  have hBridge16 : q11EdgeS005G002082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G002082E2LogY) = N3.frac (137525815987) (961985811789) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-137525815987) (961985811789))
  have hInt18 : (961985811789 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (37329257941224089960056726589062144840595765506125146507492115419667579910365981267973024341742495832359798156506892763055 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (35910216504069431028587934712268968412650015482805683514836360822505801276598446346160597367944612212091589685115468907241433402655395 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-137525815987 : Int) * (37586730207401559653929921559209994173259912658503965078648714774424684966399988159645763257562846887543020918832327380276 : Int) * (35910216504069431028587934712268968412650015482805683514836360822505801276598446346160597367944612212091589685115468907241433402655395 : Int) = (-5169145742056121238383169793745257783763084944197108272116117130681577438479570049482422016863753767144097177429426318206778949272412 : Int) * 961985811789 * 37329257941224089960056726589062144840595765506125146507492115419667579910365981267973024341742495832359798156506892763055 := by decide +kernel
  have hBridge22 : (q11EdgeS005G002082E2LogY * q11EdgeS005G002082E2LogH0) = N3.frac (-5169145742056121238383169793745257783763084944197108272116117130681577438479570049482422016863753767144097177429426318206778949272412) (35910216504069431028587934712268968412650015482805683514836360822505801276598446346160597367944612212091589685115468907241433402655395) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (35910216504069431028587934712268968412650015482805683514836360822505801276598446346160597367944612212091589685115468907241433402655395 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (35910216504069431028587934712268968412650015482805683514836360822505801276598446346160597367944612212091589685115468907241433402655395 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-5169145742056121238383169793745257783763084944197108272116117130681577438479570049482422016863753767144097177429426318206778949272412 : Int) * (35910216504069431028587934712268968412650015482805683514836360822505801276598446346160597367944612212091589685115468907241433402655395 : Int) = (-10338291484112242476766339587490515567526169888394216544232234261363154876959140098964844033727507534288194354858852636413557898544824 : Int) * 1 * 35910216504069431028587934712268968412650015482805683514836360822505801276598446346160597367944612212091589685115468907241433402655395 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G002082E2LogY * q11EdgeS005G002082E2LogH0)) = N3.frac (-10338291484112242476766339587490515567526169888394216544232234261363154876959140098964844033727507534288194354858852636413557898544824) (35910216504069431028587934712268968412650015482805683514836360822505801276598446346160597367944612212091589685115468907241433402655395) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (961985811789 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (628093068639745040546463811646418103937394979654004440497506752569686526949644889761590239315770445549776926270096422671527982772171466678099121 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (604216620514449230820076710019990712350321086736390600036604780401259055420910165202578801039760215972176378825799907038974710604116975010633946062592337469 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (137525815987 : Int) * (45773146286203551508066691739678420733518780648501331713779543023770441505843873391069998528891560885784764197035483186213009678818481 : Int) * (604216620514449230820076710019990712350321086736390600036604780401259055420910165202578801039760215972176378825799907038974710604116975010633946062592337469 : Int) = (6294989293302462061524256194314867396352669390474410672593692786172003305462431717131618306720701505455642205049687671576762824474640389580855747 : Int) * 961985811789 * 628093068639745040546463811646418103937394979654004440497506752569686526949644889761590239315770445549776926270096422671527982772171466678099121 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G002082E2LogY) * q11EdgeS005G002082E2LogP6) = N3.frac (6294989293302462061524256194314867396352669390474410672593692786172003305462431717131618306720701505455642205049687671576762824474640389580855747) (604216620514449230820076710019990712350321086736390600036604780401259055420910165202578801039760215972176378825799907038974710604116975010633946062592337469) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (961985811789 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (961985811789 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (925416702083341331380521 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-137525815987 : Int) * (-137525815987 : Int) * (925416702083341331380521 : Int) = (18913350062890184784169 : Int) * 961985811789 * 961985811789 := by decide +kernel
  have hBridge37 : (q11EdgeS005G002082E2LogY * q11EdgeS005G002082E2LogY) = N3.frac (18913350062890184784169) (925416702083341331380521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G002082E2LogY ^ 2) = (q11EdgeS005G002082E2LogY * q11EdgeS005G002082E2LogY) := pow_two q11EdgeS005G002082E2LogY
  have hBridge39 : (q11EdgeS005G002082E2LogY ^ 2) = N3.frac (18913350062890184784169) (925416702083341331380521) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (925416702083341331380521 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (925416702083341331380521 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 925416702083341331380521 - (18913350062890184784169 : Int) * 1) * (925416702083341331380521 : Int) = (906503352020451146596352 : Int) * 1 * 925416702083341331380521 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G002082E2LogY ^ 2)) = N3.frac (906503352020451146596352) (925416702083341331380521) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (604216620514449230820076710019990712350321086736390600036604780401259055420910165202578801039760215972176378825799907038974710604116975010633946062592337469 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (925416702083341331380521 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (591867847867619381275986065530297650019071108069504873367492443154124226425669280868443902852085489313559573207221282170795829566733025344041192061327638528 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (906503352020451146596352 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (6294989293302462061524256194314867396352669390474410672593692786172003305462431717131618306720701505455642205049687671576762824474640389580855747 : Int) * 925416702083341331380521 * (591867847867619381275986065530297650019071108069504873367492443154124226425669280868443902852085489313559573207221282170795829566733025344041192061327638528 : Int) = (6294989293302462061524256194314867396352669390474410672593692786172003305462431717131618306720701505455642205049687671576762824474640389580855747 : Int) * 604216620514449230820076710019990712350321086736390600036604780401259055420910165202578801039760215972176378825799907038974710604116975010633946062592337469 * (906503352020451146596352 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G002082E2LogY) * q11EdgeS005G002082E2LogP6) / ((1 : Rat) - (q11EdgeS005G002082E2LogY ^ 2))) = N3.frac (6294989293302462061524256194314867396352669390474410672593692786172003305462431717131618306720701505455642205049687671576762824474640389580855747) (591867847867619381275986065530297650019071108069504873367492443154124226425669280868443902852085489313559573207221282170795829566733025344041192061327638528) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (591867847867619381275986065530297650019071108069504873367492443154124226425669280868443902852085489313559573207221282170795829566733025344041192061327638528 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (295933923933809690637993032765148825009535554034752436683746221577062113212834640434221951426042744656779786603610641085397914783366512672020596030663819264 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (6294989293302462061524256194314867396352669390474410672593692786172003305462431717131618306720701505455642205049687671576762824474640389580855747 : Int) * (295933923933809690637993032765148825009535554034752436683746221577062113212834640434221951426042744656779786603610641085397914783366512672020596030663819264 : Int) = (6294989293302462061524256194314867396352669390474410672593692786172003305462431717131618306720701505455642205049687671576762824474640389580855747 : Int) * 1 * 591867847867619381275986065530297650019071108069504873367492443154124226425669280868443902852085489313559573207221282170795829566733025344041192061327638528 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G002082E2LogY) * q11EdgeS005G002082E2LogP6) / ((1 : Rat) - (q11EdgeS005G002082E2LogY ^ 2)))) = N3.frac (6294989293302462061524256194314867396352669390474410672593692786172003305462431717131618306720701505455642205049687671576762824474640389580855747) (295933923933809690637993032765148825009535554034752436683746221577062113212834640434221951426042744656779786603610641085397914783366512672020596030663819264) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G002082E2LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G002082E2LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G002082E2LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G002082E2LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((824459995803 : Int) * 549755813888 - (412229997901 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge71 : (q11EdgeS005G002082E2LogUp - q11EdgeS005G002082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (824459995802 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (412229997901 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 549755813888 * (824459995802 : Int) = (1 : Int) * 1099511627776 * (412229997901 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G002082E2LogUp - q11EdgeS005G002082E2LogDown) / q11EdgeS005G002082E2LogDown) = N3.frac (1) (824459995802) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (35910216504069431028587934712268968412650015482805683514836360822505801276598446346160597367944612212091589685115468907241433402655395 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (295933923933809690637993032765148825009535554034752436683746221577062113212834640434221951426042744656779786603610641085397914783366512672020596030663819264 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (16276365816359532985089616802083185375524455471911384017606042186738416226705905223882207328432350956122888263198585259696885313085158196961132781686510059520 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-10338291484112242476766339587490515567526169888394216544232234261363154876959140098964844033727507534288194354858852636413557898544824 : Int) * 295933923933809690637993032765148825009535554034752436683746221577062113212834640434221951426042744656779786603610641085397914783366512672020596030663819264 - (6294989293302462061524256194314867396352669390474410672593692786172003305462431717131618306720701505455642205049687671576762824474640389580855747 : Int) * 35910216504069431028587934712268968412650015482805683514836360822505801276598446346160597367944612212091589685115468907241433402655395) * (16276365816359532985089616802083185375524455471911384017606042186738416226705905223882207328432350956122888263198585259696885313085158196961132781686510059520 : Int) = (-4685847942602340643193068369005585927919599609157755663323141045872813448554424917995926941499193119337826566154221243126910310859483932667674952967600507109 : Int) * 35910216504069431028587934712268968412650015482805683514836360822505801276598446346160597367944612212091589685115468907241433402655395 * 295933923933809690637993032765148825009535554034752436683746221577062113212834640434221951426042744656779786603610641085397914783366512672020596030663819264 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G002082E2LogY * q11EdgeS005G002082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS005G002082E2LogY) * q11EdgeS005G002082E2LogP6) / ((1 : Rat) - (q11EdgeS005G002082E2LogY ^ 2))))) = N3.frac (-4685847942602340643193068369005585927919599609157755663323141045872813448554424917995926941499193119337826566154221243126910310859483932667674952967600507109) (16276365816359532985089616802083185375524455471911384017606042186738416226705905223882207328432350956122888263198585259696885313085158196961132781686510059520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G002082E2LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (16276365816359532985089616802083185375524455471911384017606042186738416226705905223882207328432350956122888263198585259696885313085158196961132781686510059520 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (1552235204349473284253083877762144601395078227225435640106777399705735800428953668964596493571505637752808405227526212663353473003879375167954710167552000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-4685847942602340643193068369005585927919599609157755663323141045872813448554424917995926941499193119337826566154221243126910310859483932667674952967600507109 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 16276365816359532985089616802083185375524455471911384017606042186738416226705905223882207328432350956122888263198585259696885313085158196961132781686510059520) * (1552235204349473284253083877762144601395078227225435640106777399705735800428953668964596493571505637752808405227526212663353473003879375167954710167552000000000000000000000 : Int) = (629050172116235943294954496621381308389553929090900415062657940194041922046185659922472518885309601511865126096338498004341407398847419517178595517325869489020818707734059 : Int) * 16276365816359532985089616802083185375524455471911384017606042186738416226705905223882207328432350956122888263198585259696885313085158196961132781686510059520 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G002082E2LogY * q11EdgeS005G002082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS005G002082E2LogY) * q11EdgeS005G002082E2LogP6) / ((1 : Rat) - (q11EdgeS005G002082E2LogY ^ 2))))) + ((q11EdgeS005G002082E2LogK : Rat) * L2.lo)) = N3.frac (629050172116235943294954496621381308389553929090900415062657940194041922046185659922472518885309601511865126096338498004341407398847419517178595517325869489020818707734059) (1552235204349473284253083877762144601395078227225435640106777399705735800428953668964596493571505637752808405227526212663353473003879375167954710167552000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (35910216504069431028587934712268968412650015482805683514836360822505801276598446346160597367944612212091589685115468907241433402655395 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (295933923933809690637993032765148825009535554034752436683746221577062113212834640434221951426042744656779786603610641085397914783366512672020596030663819264 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (5425455272119844328363205600694395125174818490637128005868680728912805408901968407960735776144116985374296087732861753232295104361719398987044260562170019840 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-10338291484112242476766339587490515567526169888394216544232234261363154876959140098964844033727507534288194354858852636413557898544824 : Int) * 295933923933809690637993032765148825009535554034752436683746221577062113212834640434221951426042744656779786603610641085397914783366512672020596030663819264 + (6294989293302462061524256194314867396352669390474410672593692786172003305462431717131618306720701505455642205049687671576762824474640389580855747 : Int) * 35910216504069431028587934712268968412650015482805683514836360822505801276598446346160597367944612212091589685115468907241433402655395) * (5425455272119844328363205600694395125174818490637128005868680728912805408901968407960735776144116985374296087732861753232295104361719398987044260562170019840 : Int) = (-1561949313969963940309932514079305915514988065186320676790318623962502414025168184798353150871571701866183133518033533523814888995346673991821503371235458313 : Int) * 35910216504069431028587934712268968412650015482805683514836360822505801276598446346160597367944612212091589685115468907241433402655395 * 295933923933809690637993032765148825009535554034752436683746221577062113212834640434221951426042744656779786603610641085397914783366512672020596030663819264 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G002082E2LogY * q11EdgeS005G002082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS005G002082E2LogY) * q11EdgeS005G002082E2LogP6) / ((1 : Rat) - (q11EdgeS005G002082E2LogY ^ 2))))) = N3.frac (-1561949313969963940309932514079305915514988065186320676790318623962502414025168184798353150871571701866183133518033533523814888995346673991821503371235458313) (5425455272119844328363205600694395125174818490637128005868680728912805408901968407960735776144116985374296087732861753232295104361719398987044260562170019840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (5425455272119844328363205600694395125174818490637128005868680728912805408901968407960735776144116985374296087732861753232295104361719398987044260562170019840 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (824459995802 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (5425455272119844328363205600694395125174818490637128005868680728912805408901968407960735776144116985374296087732861753232295104361719398987044260562170019840 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-1561949313969963940309932514079305915514988065186320676790318623962502414025168184798353150871571701866183133518033533523814888995346673991821503371235458313 : Int) * 824459995802 + (1 : Int) * 5425455272119844328363205600694395125174818490637128005868680728912805408901968407960735776144116985374296087732861753232295104361719398987044260562170019840) * (5425455272119844328363205600694395125174818490637128005868680728912805408901968407960735776144116985374296087732861753232295104361719398987044260562170019840 : Int) = (-1561949313963383323542902854039578435167281253910033152558103410692352078002797280168880494778508428869526246555245881536434755579226916592757314738362416393 : Int) * 5425455272119844328363205600694395125174818490637128005868680728912805408901968407960735776144116985374296087732861753232295104361719398987044260562170019840 * 824459995802 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G002082E2LogY * q11EdgeS005G002082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS005G002082E2LogY) * q11EdgeS005G002082E2LogP6) / ((1 : Rat) - (q11EdgeS005G002082E2LogY ^ 2))))) + ((q11EdgeS005G002082E2LogUp - q11EdgeS005G002082E2LogDown) / q11EdgeS005G002082E2LogDown)) = N3.frac (-1561949313963383323542902854039578435167281253910033152558103410692352078002797280168880494778508428869526246555245881536434755579226916592757314738362416393) (5425455272119844328363205600694395125174818490637128005868680728912805408901968407960735776144116985374296087732861753232295104361719398987044260562170019840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G002082E2LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (5425455272119844328363205600694395125174818490637128005868680728912805408901968407960735776144116985374296087732861753232295104361719398987044260562170019840 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (517411734783157761417694625920714867131692742408478546702259133235245266809651222988198831190501879250936135075842070887784491001293125055984903389184000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-1561949313963383323542902854039578435167281253910033152558103410692352078002797280168880494778508428869526246555245881536434755579226916592757314738362416393 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 5425455272119844328363205600694395125174818490637128005868680728912805408901968407960735776144116985374296087732861753232295104361719398987044260562170019840) * (517411734783157761417694625920714867131692742408478546702259133235245266809651222988198831190501879250936135075842070887784491001293125055984903389184000000000000000000000 : Int) = (209683390728051912859126352793242944833809358969813643368777319343463440675056802910635926342557199640343503902208274787512839267461779461719211699083751849497352369769287 : Int) * 5425455272119844328363205600694395125174818490637128005868680728912805408901968407960735776144116985374296087732861753232295104361719398987044260562170019840 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G002082E2LogY * q11EdgeS005G002082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS005G002082E2LogY) * q11EdgeS005G002082E2LogP6) / ((1 : Rat) - (q11EdgeS005G002082E2LogY ^ 2))))) + ((q11EdgeS005G002082E2LogUp - q11EdgeS005G002082E2LogDown) / q11EdgeS005G002082E2LogDown)) + ((q11EdgeS005G002082E2LogK : Rat) * L2.hi)) = N3.frac (209683390728051912859126352793242944833809358969813643368777319343463440675056802910635926342557199640343503902208274787512839267461779461719211699083751849497352369769287) (517411734783157761417694625920714867131692742408478546702259133235245266809651222988198831190501879250936135075842070887784491001293125055984903389184000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1552235204349473284253083877762144601395078227225435640106777399705735800428953668964596493571505637752808405227526212663353473003879375167954710167552000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (445581943225 : Int) * 1552235204349473284253083877762144601395078227225435640106777399705735800428953668964596493571505637752808405227526212663353473003879375167954710167552000000000000000000000 ≤ (629050172116235943294954496621381308389553929090900415062657940194041922046185659922472518885309601511865126096338498004341407398847419517178595517325869489020818707734059 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (629050172116235943294954496621381308389553929090900415062657940194041922046185659922472518885309601511865126096338498004341407398847419517178595517325869489020818707734059 : Int) * 1099511627776 < ((445581943225 : Int)+1) * 1552235204349473284253083877762144601395078227225435640106777399705735800428953668964596493571505637752808405227526212663353473003879375167954710167552000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G002082E2LogY * q11EdgeS005G002082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS005G002082E2LogY) * q11EdgeS005G002082E2LogP6) / ((1 : Rat) - (q11EdgeS005G002082E2LogY ^ 2))))) + ((q11EdgeS005G002082E2LogK : Rat) * L2.lo))) = N3.frac (445581943225) 1099511627776 := root129_rdn_cert (445581943225 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (517411734783157761417694625920714867131692742408478546702259133235245266809651222988198831190501879250936135075842070887784491001293125055984903389184000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((445581943274 : Int)-1) * 517411734783157761417694625920714867131692742408478546702259133235245266809651222988198831190501879250936135075842070887784491001293125055984903389184000000000000000000000 < (209683390728051912859126352793242944833809358969813643368777319343463440675056802910635926342557199640343503902208274787512839267461779461719211699083751849497352369769287 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (209683390728051912859126352793242944833809358969813643368777319343463440675056802910635926342557199640343503902208274787512839267461779461719211699083751849497352369769287 : Int) * 1099511627776 ≤ (445581943274 : Int) * 517411734783157761417694625920714867131692742408478546702259133235245266809651222988198831190501879250936135075842070887784491001293125055984903389184000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G002082E2LogY * q11EdgeS005G002082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS005G002082E2LogY) * q11EdgeS005G002082E2LogP6) / ((1 : Rat) - (q11EdgeS005G002082E2LogY ^ 2))))) + ((q11EdgeS005G002082E2LogUp - q11EdgeS005G002082E2LogDown) / q11EdgeS005G002082E2LogDown)) + ((q11EdgeS005G002082E2LogK : Rat) * L2.hi))) = N3.frac (445581943274) 1099511627776 := root129_rup_cert (445581943274 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G002082E2LogPositive.lo = N3.frac (445581943225) (1099511627776) := by simp only [q11EdgeS005G002082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G002082E2LogPositive.hi = N3.frac (222790971637) (549755813888) := by simp only [q11EdgeS005G002082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (445581943225 : Int) * 1099511627776 = (445581943225 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G002082E2LogY * q11EdgeS005G002082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS005G002082E2LogY) * q11EdgeS005G002082E2LogP6) / ((1 : Rat) - (q11EdgeS005G002082E2LogY ^ 2))))) + ((q11EdgeS005G002082E2LogK : Rat) * L2.lo))) = q11EdgeS005G002082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (445581943274 : Int) * 549755813888 = (222790971637 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G002082E2LogY * q11EdgeS005G002082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS005G002082E2LogY) * q11EdgeS005G002082E2LogP6) / ((1 : Rat) - (q11EdgeS005G002082E2LogY ^ 2))))) + ((q11EdgeS005G002082E2LogUp - q11EdgeS005G002082E2LogDown) / q11EdgeS005G002082E2LogDown)) + ((q11EdgeS005G002082E2LogK : Rat) * L2.hi))) = q11EdgeS005G002082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G002082E2LogValue : QI := ⟨((445581943225 : Rat) / 1099511627776), ((222790971637 : Rat) / 549755813888)⟩
theorem q11EdgeS005G002082E2LogValue_exact : logI q11EdgeS005G002082E2LogArgument = q11EdgeS005G002082E2LogValue := by
  refine q11LogI082_exact q11EdgeS005G002082E2LogArgument q11EdgeS005G002082E2LogK q11EdgeS005G002082E2LogPositive q11EdgeS005G002082E2LogValue q11EdgeS005G002082E2LogK_exact q11EdgeS005G002082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G002082E2LogArgument = N3.frac (365092996908073981796726343163019461369441) (243446618006775326481245492220636025000000) := by simp only [q11EdgeS005G002082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (243446618006775326481245492220636025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 243446618006775326481245492220636025000000 < (365092996908073981796726343163019461369441 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G002082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G002082E2LogPositive.lo = N3.frac (445581943225) (1099511627776) := by simp only [q11EdgeS005G002082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G002082E2LogPositive.hi = N3.frac (222790971637) (549755813888) := by simp only [q11EdgeS005G002082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G002082E2LogValue.lo = N3.frac (445581943225) (1099511627776) := by simp only [q11EdgeS005G002082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G002082E2LogValue.hi = N3.frac (222790971637) (549755813888) := by simp only [q11EdgeS005G002082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (445581943225 : Int) * 1099511627776 = (445581943225 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G002082E2LogPositive.lo = q11EdgeS005G002082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (222790971637 : Int) * 549755813888 = (222790971637 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G002082E2LogPositive.hi = q11EdgeS005G002082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G002082E2AtanMagnitude : Rat := ((261977843260558888271 : Rat) / 544481961637500000000)
def q11EdgeS005G002082E2AtanReduced : Rat := ((261977843260558888271 : Rat) / 544481961637500000000)
def q11EdgeS005G002082E2AtanRatio : Rat := ((-20526275116382223458 : Rat) / 1350941766535558888271)
def q11EdgeS005G002082E2AtanDown : Rat := ((-16706033321 : Rat) / 1099511627776)
def q11EdgeS005G002082E2AtanUp : Rat := ((-2088254165 : Rat) / 137438953472)
def q11EdgeS005G002082E2AtanIndex : Nat := 2
theorem q11EdgeS005G002082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G002082E2AtanArgument = q11EdgeS005G002082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS005G002082E2AtanArgument = N3.frac (-261977843260558888271) (544481961637500000000) := by simp only [q11EdgeS005G002082E2AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (544481961637500000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-261977843260558888271 : Int) * 1 < (0 : Int) * 544481961637500000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G002082E2AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G002082E2AtanArgument) = N3.frac (261977843260558888271) (544481961637500000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-261977843260558888271) (544481961637500000000))
  have hBridge8 : q11EdgeS005G002082E2AtanMagnitude = N3.frac (261977843260558888271) (544481961637500000000) := by simp only [q11EdgeS005G002082E2AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (544481961637500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (544481961637500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (261977843260558888271 : Int) * 544481961637500000000 = (261977843260558888271 : Int) * 544481961637500000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G002082E2AtanArgument) = q11EdgeS005G002082E2AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G002082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS005G002082E2AtanMagnitude = q11EdgeS005G002082E2AtanReduced := by
  have hBridge1 : q11EdgeS005G002082E2AtanMagnitude = N3.frac (261977843260558888271) (544481961637500000000) := by simp only [q11EdgeS005G002082E2AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (544481961637500000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (261977843260558888271 : Int) * 1 ≤ (1 : Int) * 544481961637500000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G002082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G002082E2AtanReduced = N3.frac (261977843260558888271) (544481961637500000000) := by simp only [q11EdgeS005G002082E2AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (544481961637500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (544481961637500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (261977843260558888271 : Int) * 544481961637500000000 = (261977843260558888271 : Int) * 544481961637500000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G002082E2AtanMagnitude = q11EdgeS005G002082E2AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G002082E2AtanIndex_exact : atIdx q11EdgeS005G002082E2AtanReduced = q11EdgeS005G002082E2AtanIndex := by
  have hBridge1 : q11EdgeS005G002082E2AtanReduced = N3.frac (261977843260558888271) (544481961637500000000) := by simp only [q11EdgeS005G002082E2AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt12 : (1 : Int) * 544481961637500000000 ≤ (261977843260558888271 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G002082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (544481961637500000000 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 544481961637500000000 ≤ (261977843260558888271 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G002082E2AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (544481961637500000000 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (261977843260558888271 : Int) * 8 < (5 : Int) * 544481961637500000000 := by decide +kernel
  have hBridge37 : q11EdgeS005G002082E2AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G002082E2AtanIndex]
theorem q11EdgeS005G002082E2AtanRatio_exact : (q11EdgeS005G002082E2AtanReduced - (q11EdgeS005G002082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS005G002082E2AtanReduced * ((q11EdgeS005G002082E2AtanIndex : Rat) / 4)) = q11EdgeS005G002082E2AtanRatio := by
  have hBridge1 : q11EdgeS005G002082E2AtanReduced = N3.frac (261977843260558888271) (544481961637500000000) := by simp only [q11EdgeS005G002082E2AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G002082E2AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G002082E2AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G002082E2AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G002082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (544481961637500000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (544481961637500000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((261977843260558888271 : Int) * 2 - (1 : Int) * 544481961637500000000) * (544481961637500000000 : Int) = (-10263137558191111729 : Int) * 544481961637500000000 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G002082E2AtanReduced - ((q11EdgeS005G002082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (-10263137558191111729) (544481961637500000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (544481961637500000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1088963923275000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (261977843260558888271 : Int) * (1 : Int) * (1088963923275000000000 : Int) = (261977843260558888271 : Int) * 544481961637500000000 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G002082E2AtanReduced * ((q11EdgeS005G002082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (261977843260558888271) (1088963923275000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1088963923275000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1088963923275000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1088963923275000000000 + (261977843260558888271 : Int) * 1) * (1088963923275000000000 : Int) = (1350941766535558888271 : Int) * 1 * 1088963923275000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G002082E2AtanReduced * ((q11EdgeS005G002082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1350941766535558888271) (1088963923275000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (544481961637500000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1088963923275000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1350941766535558888271 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1350941766535558888271 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-10263137558191111729 : Int) * 1088963923275000000000 * (1350941766535558888271 : Int) = (-20526275116382223458 : Int) * 544481961637500000000 * (1350941766535558888271 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G002082E2AtanReduced - ((q11EdgeS005G002082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G002082E2AtanReduced * ((q11EdgeS005G002082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-20526275116382223458) (1350941766535558888271) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G002082E2AtanRatio = N3.frac (-20526275116382223458) (1350941766535558888271) := by simp only [q11EdgeS005G002082E2AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (1350941766535558888271 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1350941766535558888271 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-20526275116382223458 : Int) * 1350941766535558888271 = (-20526275116382223458 : Int) * 1350941766535558888271 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G002082E2AtanReduced - ((q11EdgeS005G002082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G002082E2AtanReduced * ((q11EdgeS005G002082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G002082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G002082E2AtanDown_exact : rdn q11EdgeS005G002082E2AtanRatio = q11EdgeS005G002082E2AtanDown := by
  have hBridge1 : q11EdgeS005G002082E2AtanRatio = N3.frac (-20526275116382223458) (1350941766535558888271) := by simp only [q11EdgeS005G002082E2AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1350941766535558888271 : Nat) := by decide +kernel
  have hInt3 : (-16706033321 : Int) * 1350941766535558888271 ≤ (-20526275116382223458 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-20526275116382223458 : Int) * 1099511627776 < ((-16706033321 : Int)+1) * 1350941766535558888271 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G002082E2AtanRatio) = N3.frac (-16706033321) 1099511627776 := root129_rdn_cert (-16706033321 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G002082E2AtanDown = N3.frac (-16706033321) (1099511627776) := by simp only [q11EdgeS005G002082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-16706033321 : Int) * 1099511627776 = (-16706033321 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G002082E2AtanRatio) = q11EdgeS005G002082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G002082E2AtanUp_exact : rup q11EdgeS005G002082E2AtanRatio = q11EdgeS005G002082E2AtanUp := by
  have hBridge1 : q11EdgeS005G002082E2AtanRatio = N3.frac (-20526275116382223458) (1350941766535558888271) := by simp only [q11EdgeS005G002082E2AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1350941766535558888271 : Nat) := by decide +kernel
  have hInt3 : ((-16706033320 : Int)-1) * 1350941766535558888271 < (-20526275116382223458 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-20526275116382223458 : Int) * 1099511627776 ≤ (-16706033320 : Int) * 1350941766535558888271 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G002082E2AtanRatio) = N3.frac (-16706033320) 1099511627776 := root129_rup_cert (-16706033320 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G002082E2AtanUp = N3.frac (-2088254165) (137438953472) := by simp only [q11EdgeS005G002082E2AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-16706033320 : Int) * 137438953472 = (-2088254165 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G002082E2AtanRatio) = q11EdgeS005G002082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G002082E2AtanH0 : Rat := ((8946807385927919492733702905834555421080584720250891793101497114765600442295421973477648535755578524972606101282203337063893 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G002082E2AtanH1 : Rat := ((2466723356154334277374396826873551428704159294875568425197894146664939870325634694921615307609910267 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G002082E2AtanH2 : Rat := ((1224223145224022589311205778033112381507076677442870102305111191453580906293 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G002082E2AtanH3 : Rat := ((144662687127500313678917559083985749867655823908895 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G002082E2AtanH4 : Rat := ((13295672191817019661166567 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G002082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G002082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G002082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G002082E2AtanP1 : Rat := ((279091549322362289041 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G002082E2AtanP2 : Rat := ((77892092903156582279194274413753228699681 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G002082E2AtanP3 : Rat := ((21739024888303350904302067516032778750703815231602543106495921 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G002082E2AtanP4 : Rat := ((6067178136833976010284952331253642375285468158462533675802535912598529130089501761 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G002082E2AtanP5 : Rat := ((1693298146223757752748577300777477954590954066801305863429694836943505379536171315941088045879160501201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G002082E2AtanP6 : Rat := ((472585203094272518260931925772926714694901974312280536453532967703036700473790600241144319733692326673531256795587189638241 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G002082E2AtanH6_exact : hsum (-q11EdgeS005G002082E2AtanDown ^ 2) 6 0 = q11EdgeS005G002082E2AtanH6 := by
  have hBridge1 : q11EdgeS005G002082E2AtanDown = N3.frac (-16706033321) (1099511627776) := by simp only [q11EdgeS005G002082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-16706033321 : Int) * (-16706033321 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (279091549322362289041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G002082E2AtanDown * q11EdgeS005G002082E2AtanDown) = N3.frac (279091549322362289041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082E2AtanDown ^ 2) = (q11EdgeS005G002082E2AtanDown * q11EdgeS005G002082E2AtanDown) := pow_two q11EdgeS005G002082E2AtanDown
  have hBridge8 : (q11EdgeS005G002082E2AtanDown ^ 2) = N3.frac (279091549322362289041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G002082E2AtanDown ^ 2)) = N3.frac (-279091549322362289041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (279091549322362289041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G002082E2AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G002082E2AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G002082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G002082E2AtanH5_exact : hsum (-q11EdgeS005G002082E2AtanDown ^ 2) 5 1 = q11EdgeS005G002082E2AtanH5 := by
  have hBridge1 : q11EdgeS005G002082E2AtanDown = N3.frac (-16706033321) (1099511627776) := by simp only [q11EdgeS005G002082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-16706033321 : Int) * (-16706033321 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (279091549322362289041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G002082E2AtanDown * q11EdgeS005G002082E2AtanDown) = N3.frac (279091549322362289041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082E2AtanDown ^ 2) = (q11EdgeS005G002082E2AtanDown * q11EdgeS005G002082E2AtanDown) := pow_two q11EdgeS005G002082E2AtanDown
  have hBridge8 : (q11EdgeS005G002082E2AtanDown ^ 2) = N3.frac (279091549322362289041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G002082E2AtanDown ^ 2)) = N3.frac (-279091549322362289041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (279091549322362289041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G002082E2AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G002082E2AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G002082E2AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G002082E2AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-279091549322362289041 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G002082E2AtanDown ^ 2)) * q11EdgeS005G002082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G002082E2AtanDown ^ 2)) * q11EdgeS005G002082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G002082E2AtanDown ^ 2)) * q11EdgeS005G002082E2AtanH6)) = q11EdgeS005G002082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G002082E2AtanDown ^ 2) 5 0 q11EdgeS005G002082E2AtanH6 q11EdgeS005G002082E2AtanH5 q11EdgeS005G002082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_7624bbc071c3ed32 : q11EdgeS005G002082E2AtanH4 = N3.frac (13295672191817019661166567) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G002082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082E2AtanH4_exact : hsum (-q11EdgeS005G002082E2AtanDown ^ 2) 4 2 = q11EdgeS005G002082E2AtanH4 := by
  have hBridge1 : q11EdgeS005G002082E2AtanDown = N3.frac (-16706033321) (1099511627776) := by simp only [q11EdgeS005G002082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-16706033321 : Int) * (-16706033321 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (279091549322362289041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G002082E2AtanDown * q11EdgeS005G002082E2AtanDown) = N3.frac (279091549322362289041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082E2AtanDown ^ 2) = (q11EdgeS005G002082E2AtanDown * q11EdgeS005G002082E2AtanDown) := pow_two q11EdgeS005G002082E2AtanDown
  have hBridge8 : (q11EdgeS005G002082E2AtanDown ^ 2) = N3.frac (279091549322362289041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G002082E2AtanDown ^ 2)) = N3.frac (-279091549322362289041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (279091549322362289041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G002082E2AtanH4 = N3.frac (13295672191817019661166567) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7624bbc071c3ed32
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G002082E2AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G002082E2AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-279091549322362289041 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-279091549322362289041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G002082E2AtanDown ^ 2)) * q11EdgeS005G002082E2AtanH5) = N3.frac (-279091549322362289041) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-279091549322362289041 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13295672191817019661166567 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G002082E2AtanDown ^ 2)) * q11EdgeS005G002082E2AtanH5)) = N3.frac (13295672191817019661166567) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13295672191817019661166567 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13295672191817019661166567 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G002082E2AtanDown ^ 2)) * q11EdgeS005G002082E2AtanH5)) = q11EdgeS005G002082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G002082E2AtanDown ^ 2) 4 1 q11EdgeS005G002082E2AtanH5 q11EdgeS005G002082E2AtanH4 q11EdgeS005G002082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_10c1e63dfa5800b4 : q11EdgeS005G002082E2AtanH3 = N3.frac (144662687127500313678917559083985749867655823908895) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G002082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082E2AtanH3_exact : hsum (-q11EdgeS005G002082E2AtanDown ^ 2) 3 3 = q11EdgeS005G002082E2AtanH3 := by
  have hBridge1 : q11EdgeS005G002082E2AtanDown = N3.frac (-16706033321) (1099511627776) := by simp only [q11EdgeS005G002082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-16706033321 : Int) * (-16706033321 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (279091549322362289041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G002082E2AtanDown * q11EdgeS005G002082E2AtanDown) = N3.frac (279091549322362289041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082E2AtanDown ^ 2) = (q11EdgeS005G002082E2AtanDown * q11EdgeS005G002082E2AtanDown) := pow_two q11EdgeS005G002082E2AtanDown
  have hBridge8 : (q11EdgeS005G002082E2AtanDown ^ 2) = N3.frac (279091549322362289041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G002082E2AtanDown ^ 2)) = N3.frac (-279091549322362289041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (279091549322362289041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G002082E2AtanH3 = N3.frac (144662687127500313678917559083985749867655823908895) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_10c1e63dfa5800b4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G002082E2AtanH4 = N3.frac (13295672191817019661166567) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7624bbc071c3ed32
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-279091549322362289041 : Int) * (13295672191817019661166567 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-3710709751296460463891336418038439754499692247 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G002082E2AtanDown ^ 2)) * q11EdgeS005G002082E2AtanH4) = N3.frac (-3710709751296460463891336418038439754499692247) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-3710709751296460463891336418038439754499692247 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144662687127500313678917559083985749867655823908895 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G002082E2AtanDown ^ 2)) * q11EdgeS005G002082E2AtanH4)) = N3.frac (144662687127500313678917559083985749867655823908895) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144662687127500313678917559083985749867655823908895 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144662687127500313678917559083985749867655823908895 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G002082E2AtanDown ^ 2)) * q11EdgeS005G002082E2AtanH4)) = q11EdgeS005G002082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G002082E2AtanDown ^ 2) 3 2 q11EdgeS005G002082E2AtanH4 q11EdgeS005G002082E2AtanH3 q11EdgeS005G002082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_3b04731e3ae901d0 : q11EdgeS005G002082E2AtanH2 = N3.frac (1224223145224022589311205778033112381507076677442870102305111191453580906293) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G002082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082E2AtanH2_exact : hsum (-q11EdgeS005G002082E2AtanDown ^ 2) 2 4 = q11EdgeS005G002082E2AtanH2 := by
  have hBridge1 : q11EdgeS005G002082E2AtanDown = N3.frac (-16706033321) (1099511627776) := by simp only [q11EdgeS005G002082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-16706033321 : Int) * (-16706033321 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (279091549322362289041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G002082E2AtanDown * q11EdgeS005G002082E2AtanDown) = N3.frac (279091549322362289041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082E2AtanDown ^ 2) = (q11EdgeS005G002082E2AtanDown * q11EdgeS005G002082E2AtanDown) := pow_two q11EdgeS005G002082E2AtanDown
  have hBridge8 : (q11EdgeS005G002082E2AtanDown ^ 2) = N3.frac (279091549322362289041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G002082E2AtanDown ^ 2)) = N3.frac (-279091549322362289041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (279091549322362289041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G002082E2AtanH2 = N3.frac (1224223145224022589311205778033112381507076677442870102305111191453580906293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3b04731e3ae901d0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G002082E2AtanH3 = N3.frac (144662687127500313678917559083985749867655823908895) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_10c1e63dfa5800b4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-279091549322362289041 : Int) * (144662687127500313678917559083985749867655823908895 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-40374133479550218003877996346029992273932618386767134632381208440919695 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G002082E2AtanDown ^ 2)) * q11EdgeS005G002082E2AtanH3) = N3.frac (-40374133479550218003877996346029992273932618386767134632381208440919695) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-40374133479550218003877996346029992273932618386767134632381208440919695 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224223145224022589311205778033112381507076677442870102305111191453580906293 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G002082E2AtanDown ^ 2)) * q11EdgeS005G002082E2AtanH3)) = N3.frac (1224223145224022589311205778033112381507076677442870102305111191453580906293) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224223145224022589311205778033112381507076677442870102305111191453580906293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224223145224022589311205778033112381507076677442870102305111191453580906293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G002082E2AtanDown ^ 2)) * q11EdgeS005G002082E2AtanH3)) = q11EdgeS005G002082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G002082E2AtanDown ^ 2) 2 3 q11EdgeS005G002082E2AtanH3 q11EdgeS005G002082E2AtanH2 q11EdgeS005G002082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_323e54b5d7ca6e3f : q11EdgeS005G002082E2AtanH1 = N3.frac (2466723356154334277374396826873551428704159294875568425197894146664939870325634694921615307609910267) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G002082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082E2AtanH1_exact : hsum (-q11EdgeS005G002082E2AtanDown ^ 2) 1 5 = q11EdgeS005G002082E2AtanH1 := by
  have hBridge1 : q11EdgeS005G002082E2AtanDown = N3.frac (-16706033321) (1099511627776) := by simp only [q11EdgeS005G002082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-16706033321 : Int) * (-16706033321 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (279091549322362289041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G002082E2AtanDown * q11EdgeS005G002082E2AtanDown) = N3.frac (279091549322362289041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082E2AtanDown ^ 2) = (q11EdgeS005G002082E2AtanDown * q11EdgeS005G002082E2AtanDown) := pow_two q11EdgeS005G002082E2AtanDown
  have hBridge8 : (q11EdgeS005G002082E2AtanDown ^ 2) = N3.frac (279091549322362289041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G002082E2AtanDown ^ 2)) = N3.frac (-279091549322362289041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (279091549322362289041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G002082E2AtanH1 = N3.frac (2466723356154334277374396826873551428704159294875568425197894146664939870325634694921615307609910267) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_323e54b5d7ca6e3f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G002082E2AtanH2 = N3.frac (1224223145224022589311205778033112381507076677442870102305111191453580906293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3b04731e3ae901d0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-279091549322362289041 : Int) * (1224223145224022589311205778033112381507076677442870102305111191453580906293 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-341670334316867791853243752281263661964428446365524090938910369723912951005140354905902801835013 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G002082E2AtanDown ^ 2)) * q11EdgeS005G002082E2AtanH2) = N3.frac (-341670334316867791853243752281263661964428446365524090938910369723912951005140354905902801835013) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-341670334316867791853243752281263661964428446365524090938910369723912951005140354905902801835013 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466723356154334277374396826873551428704159294875568425197894146664939870325634694921615307609910267 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G002082E2AtanDown ^ 2)) * q11EdgeS005G002082E2AtanH2)) = N3.frac (2466723356154334277374396826873551428704159294875568425197894146664939870325634694921615307609910267) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466723356154334277374396826873551428704159294875568425197894146664939870325634694921615307609910267 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466723356154334277374396826873551428704159294875568425197894146664939870325634694921615307609910267 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G002082E2AtanDown ^ 2)) * q11EdgeS005G002082E2AtanH2)) = q11EdgeS005G002082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G002082E2AtanDown ^ 2) 1 4 q11EdgeS005G002082E2AtanH2 q11EdgeS005G002082E2AtanH1 q11EdgeS005G002082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_6c87290a759702fa : q11EdgeS005G002082E2AtanH0 = N3.frac (8946807385927919492733702905834555421080584720250891793101497114765600442295421973477648535755578524972606101282203337063893) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G002082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082E2AtanH0_exact : hsum (-q11EdgeS005G002082E2AtanDown ^ 2) 0 6 = q11EdgeS005G002082E2AtanH0 := by
  have hBridge1 : q11EdgeS005G002082E2AtanDown = N3.frac (-16706033321) (1099511627776) := by simp only [q11EdgeS005G002082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-16706033321 : Int) * (-16706033321 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (279091549322362289041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G002082E2AtanDown * q11EdgeS005G002082E2AtanDown) = N3.frac (279091549322362289041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082E2AtanDown ^ 2) = (q11EdgeS005G002082E2AtanDown * q11EdgeS005G002082E2AtanDown) := pow_two q11EdgeS005G002082E2AtanDown
  have hBridge8 : (q11EdgeS005G002082E2AtanDown ^ 2) = N3.frac (279091549322362289041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G002082E2AtanDown ^ 2)) = N3.frac (-279091549322362289041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (279091549322362289041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G002082E2AtanH0 = N3.frac (8946807385927919492733702905834555421080584720250891793101497114765600442295421973477648535755578524972606101282203337063893) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6c87290a759702fa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G002082E2AtanH1 = N3.frac (2466723356154334277374396826873551428704159294875568425197894146664939870325634694921615307609910267) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_323e54b5d7ca6e3f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-279091549322362289041 : Int) * (2466723356154334277374396826873551428704159294875568425197894146664939870325634694921615307609910267 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-688441643218770424057025155880723471845851902367678856737555647743567992932765914072613360099060952798389603366727483947 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G002082E2AtanDown ^ 2)) * q11EdgeS005G002082E2AtanH1) = N3.frac (-688441643218770424057025155880723471845851902367678856737555647743567992932765914072613360099060952798389603366727483947) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-688441643218770424057025155880723471845851902367678856737555647743567992932765914072613360099060952798389603366727483947 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8946807385927919492733702905834555421080584720250891793101497114765600442295421973477648535755578524972606101282203337063893 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G002082E2AtanDown ^ 2)) * q11EdgeS005G002082E2AtanH1)) = N3.frac (8946807385927919492733702905834555421080584720250891793101497114765600442295421973477648535755578524972606101282203337063893) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8946807385927919492733702905834555421080584720250891793101497114765600442295421973477648535755578524972606101282203337063893 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8946807385927919492733702905834555421080584720250891793101497114765600442295421973477648535755578524972606101282203337063893 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G002082E2AtanDown ^ 2)) * q11EdgeS005G002082E2AtanH1)) = q11EdgeS005G002082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G002082E2AtanDown ^ 2) 0 5 q11EdgeS005G002082E2AtanH1 q11EdgeS005G002082E2AtanH0 q11EdgeS005G002082E2AtanH1_exact hBridge33
theorem q11EdgeS005G002082E2AtanP0_exact : (q11EdgeS005G002082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G002082E2AtanP0 := by
  have hBridge1 : q11EdgeS005G002082E2AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G002082E2AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G002082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_474640748a557399 : q11EdgeS005G002082E2AtanP1 = N3.frac (279091549322362289041) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G002082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082E2AtanP1_exact : (q11EdgeS005G002082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G002082E2AtanP1 := by
  have hBridge1 : q11EdgeS005G002082E2AtanP1 = N3.frac (279091549322362289041) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_474640748a557399
  have hBridge2 : q11EdgeS005G002082E2AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G002082E2AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G002082E2AtanDown = N3.frac (-16706033321) (1099511627776) := by simp only [q11EdgeS005G002082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-16706033321 : Int) * (-16706033321 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (279091549322362289041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G002082E2AtanDown * q11EdgeS005G002082E2AtanDown) = N3.frac (279091549322362289041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082E2AtanDown ^ 2) = (q11EdgeS005G002082E2AtanDown * q11EdgeS005G002082E2AtanDown) := pow_two q11EdgeS005G002082E2AtanDown
  have hBridge10 : (q11EdgeS005G002082E2AtanDown ^ 2) = N3.frac (279091549322362289041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (279091549322362289041 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (279091549322362289041 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G002082E2AtanP0 * (q11EdgeS005G002082E2AtanDown ^ 2)) = N3.frac (279091549322362289041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (279091549322362289041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (279091549322362289041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G002082E2AtanP0 * (q11EdgeS005G002082E2AtanDown ^ 2)) = q11EdgeS005G002082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082E2AtanDown ^ 2) 0 q11EdgeS005G002082E2AtanP0 q11EdgeS005G002082E2AtanP1 q11EdgeS005G002082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_6af3c8a384f84f1f : q11EdgeS005G002082E2AtanP2 = N3.frac (77892092903156582279194274413753228699681) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G002082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082E2AtanP2_exact : (q11EdgeS005G002082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G002082E2AtanP2 := by
  have hBridge1 : q11EdgeS005G002082E2AtanP2 = N3.frac (77892092903156582279194274413753228699681) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6af3c8a384f84f1f
  have hBridge2 : q11EdgeS005G002082E2AtanP1 = N3.frac (279091549322362289041) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_474640748a557399
  have hBridge3 : q11EdgeS005G002082E2AtanDown = N3.frac (-16706033321) (1099511627776) := by simp only [q11EdgeS005G002082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-16706033321 : Int) * (-16706033321 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (279091549322362289041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G002082E2AtanDown * q11EdgeS005G002082E2AtanDown) = N3.frac (279091549322362289041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082E2AtanDown ^ 2) = (q11EdgeS005G002082E2AtanDown * q11EdgeS005G002082E2AtanDown) := pow_two q11EdgeS005G002082E2AtanDown
  have hBridge10 : (q11EdgeS005G002082E2AtanDown ^ 2) = N3.frac (279091549322362289041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (279091549322362289041 : Int) * (279091549322362289041 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (77892092903156582279194274413753228699681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G002082E2AtanP1 * (q11EdgeS005G002082E2AtanDown ^ 2)) = N3.frac (77892092903156582279194274413753228699681) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (77892092903156582279194274413753228699681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (77892092903156582279194274413753228699681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G002082E2AtanP1 * (q11EdgeS005G002082E2AtanDown ^ 2)) = q11EdgeS005G002082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082E2AtanDown ^ 2) 1 q11EdgeS005G002082E2AtanP1 q11EdgeS005G002082E2AtanP2 q11EdgeS005G002082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_2500fc8fc36dbb7a : q11EdgeS005G002082E2AtanP3 = N3.frac (21739024888303350904302067516032778750703815231602543106495921) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G002082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082E2AtanP3_exact : (q11EdgeS005G002082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G002082E2AtanP3 := by
  have hBridge1 : q11EdgeS005G002082E2AtanP3 = N3.frac (21739024888303350904302067516032778750703815231602543106495921) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2500fc8fc36dbb7a
  have hBridge2 : q11EdgeS005G002082E2AtanP2 = N3.frac (77892092903156582279194274413753228699681) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6af3c8a384f84f1f
  have hBridge3 : q11EdgeS005G002082E2AtanDown = N3.frac (-16706033321) (1099511627776) := by simp only [q11EdgeS005G002082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-16706033321 : Int) * (-16706033321 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (279091549322362289041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G002082E2AtanDown * q11EdgeS005G002082E2AtanDown) = N3.frac (279091549322362289041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082E2AtanDown ^ 2) = (q11EdgeS005G002082E2AtanDown * q11EdgeS005G002082E2AtanDown) := pow_two q11EdgeS005G002082E2AtanDown
  have hBridge10 : (q11EdgeS005G002082E2AtanDown ^ 2) = N3.frac (279091549322362289041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (77892092903156582279194274413753228699681 : Int) * (279091549322362289041 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (21739024888303350904302067516032778750703815231602543106495921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G002082E2AtanP2 * (q11EdgeS005G002082E2AtanDown ^ 2)) = N3.frac (21739024888303350904302067516032778750703815231602543106495921) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21739024888303350904302067516032778750703815231602543106495921 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (21739024888303350904302067516032778750703815231602543106495921 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G002082E2AtanP2 * (q11EdgeS005G002082E2AtanDown ^ 2)) = q11EdgeS005G002082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082E2AtanDown ^ 2) 2 q11EdgeS005G002082E2AtanP2 q11EdgeS005G002082E2AtanP3 q11EdgeS005G002082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_0a2b2ad2c30cf36c : q11EdgeS005G002082E2AtanP4 = N3.frac (6067178136833976010284952331253642375285468158462533675802535912598529130089501761) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G002082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082E2AtanP4_exact : (q11EdgeS005G002082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G002082E2AtanP4 := by
  have hBridge1 : q11EdgeS005G002082E2AtanP4 = N3.frac (6067178136833976010284952331253642375285468158462533675802535912598529130089501761) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0a2b2ad2c30cf36c
  have hBridge2 : q11EdgeS005G002082E2AtanP3 = N3.frac (21739024888303350904302067516032778750703815231602543106495921) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2500fc8fc36dbb7a
  have hBridge3 : q11EdgeS005G002082E2AtanDown = N3.frac (-16706033321) (1099511627776) := by simp only [q11EdgeS005G002082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-16706033321 : Int) * (-16706033321 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (279091549322362289041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G002082E2AtanDown * q11EdgeS005G002082E2AtanDown) = N3.frac (279091549322362289041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082E2AtanDown ^ 2) = (q11EdgeS005G002082E2AtanDown * q11EdgeS005G002082E2AtanDown) := pow_two q11EdgeS005G002082E2AtanDown
  have hBridge10 : (q11EdgeS005G002082E2AtanDown ^ 2) = N3.frac (279091549322362289041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (21739024888303350904302067516032778750703815231602543106495921 : Int) * (279091549322362289041 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (6067178136833976010284952331253642375285468158462533675802535912598529130089501761 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G002082E2AtanP3 * (q11EdgeS005G002082E2AtanDown ^ 2)) = N3.frac (6067178136833976010284952331253642375285468158462533675802535912598529130089501761) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6067178136833976010284952331253642375285468158462533675802535912598529130089501761 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (6067178136833976010284952331253642375285468158462533675802535912598529130089501761 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G002082E2AtanP3 * (q11EdgeS005G002082E2AtanDown ^ 2)) = q11EdgeS005G002082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082E2AtanDown ^ 2) 3 q11EdgeS005G002082E2AtanP3 q11EdgeS005G002082E2AtanP4 q11EdgeS005G002082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_fd33f10ff68d7987 : q11EdgeS005G002082E2AtanP5 = N3.frac (1693298146223757752748577300777477954590954066801305863429694836943505379536171315941088045879160501201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G002082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082E2AtanP5_exact : (q11EdgeS005G002082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G002082E2AtanP5 := by
  have hBridge1 : q11EdgeS005G002082E2AtanP5 = N3.frac (1693298146223757752748577300777477954590954066801305863429694836943505379536171315941088045879160501201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_fd33f10ff68d7987
  have hBridge2 : q11EdgeS005G002082E2AtanP4 = N3.frac (6067178136833976010284952331253642375285468158462533675802535912598529130089501761) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0a2b2ad2c30cf36c
  have hBridge3 : q11EdgeS005G002082E2AtanDown = N3.frac (-16706033321) (1099511627776) := by simp only [q11EdgeS005G002082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-16706033321 : Int) * (-16706033321 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (279091549322362289041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G002082E2AtanDown * q11EdgeS005G002082E2AtanDown) = N3.frac (279091549322362289041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082E2AtanDown ^ 2) = (q11EdgeS005G002082E2AtanDown * q11EdgeS005G002082E2AtanDown) := pow_two q11EdgeS005G002082E2AtanDown
  have hBridge10 : (q11EdgeS005G002082E2AtanDown ^ 2) = N3.frac (279091549322362289041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6067178136833976010284952331253642375285468158462533675802535912598529130089501761 : Int) * (279091549322362289041 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1693298146223757752748577300777477954590954066801305863429694836943505379536171315941088045879160501201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G002082E2AtanP4 * (q11EdgeS005G002082E2AtanDown ^ 2)) = N3.frac (1693298146223757752748577300777477954590954066801305863429694836943505379536171315941088045879160501201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1693298146223757752748577300777477954590954066801305863429694836943505379536171315941088045879160501201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1693298146223757752748577300777477954590954066801305863429694836943505379536171315941088045879160501201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G002082E2AtanP4 * (q11EdgeS005G002082E2AtanDown ^ 2)) = q11EdgeS005G002082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082E2AtanDown ^ 2) 4 q11EdgeS005G002082E2AtanP4 q11EdgeS005G002082E2AtanP5 q11EdgeS005G002082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_982e619b9c470c3e : q11EdgeS005G002082E2AtanP6 = N3.frac (472585203094272518260931925772926714694901974312280536453532967703036700473790600241144319733692326673531256795587189638241) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G002082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082E2AtanP6_exact : (q11EdgeS005G002082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G002082E2AtanP6 := by
  have hBridge1 : q11EdgeS005G002082E2AtanP6 = N3.frac (472585203094272518260931925772926714694901974312280536453532967703036700473790600241144319733692326673531256795587189638241) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_982e619b9c470c3e
  have hBridge2 : q11EdgeS005G002082E2AtanP5 = N3.frac (1693298146223757752748577300777477954590954066801305863429694836943505379536171315941088045879160501201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_fd33f10ff68d7987
  have hBridge3 : q11EdgeS005G002082E2AtanDown = N3.frac (-16706033321) (1099511627776) := by simp only [q11EdgeS005G002082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-16706033321 : Int) * (-16706033321 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (279091549322362289041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G002082E2AtanDown * q11EdgeS005G002082E2AtanDown) = N3.frac (279091549322362289041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082E2AtanDown ^ 2) = (q11EdgeS005G002082E2AtanDown * q11EdgeS005G002082E2AtanDown) := pow_two q11EdgeS005G002082E2AtanDown
  have hBridge10 : (q11EdgeS005G002082E2AtanDown ^ 2) = N3.frac (279091549322362289041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1693298146223757752748577300777477954590954066801305863429694836943505379536171315941088045879160501201 : Int) * (279091549322362289041 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (472585203094272518260931925772926714694901974312280536453532967703036700473790600241144319733692326673531256795587189638241 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G002082E2AtanP5 * (q11EdgeS005G002082E2AtanDown ^ 2)) = N3.frac (472585203094272518260931925772926714694901974312280536453532967703036700473790600241144319733692326673531256795587189638241) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (472585203094272518260931925772926714694901974312280536453532967703036700473790600241144319733692326673531256795587189638241 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (472585203094272518260931925772926714694901974312280536453532967703036700473790600241144319733692326673531256795587189638241 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G002082E2AtanP5 * (q11EdgeS005G002082E2AtanDown ^ 2)) = q11EdgeS005G002082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082E2AtanDown ^ 2) 5 q11EdgeS005G002082E2AtanP5 q11EdgeS005G002082E2AtanP6 q11EdgeS005G002082E2AtanP5_exact hBridge19
def q11EdgeS005G002082E2AtanSeries : QI := ⟨((-2349007677995943200044961917560889588454189287017710681727401732846330439290936112956813308677367131575825314460885239276963155617036275763357151818641681662929 : Rat) / (45045 * 2 ^ 520)), ((-2349007677855324036595923334980946703268025461326874465169296695593249104806829900116575497009747505940504518946841193437538907978976020434061920610452770143279 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G002082E2AtanShifted : QI := ⟨((6612459598669800403516673305632181155937026690268198655455939263237145987603825255768873244926392926575101674997079154095912168292364905881587858025730780805637107934603038463 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1322491919736642178397801270850104034808541882976242325377039443639413735228421778298011103148175568157832894985927855814106986648649656647708034693809496341141434849711032781 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS005G002082E2AtanPositive : QI := ⟨((6612459598669800403516673305632181155937026690268198655455939263237145987603825255768873244926392926575101674997079154095912168292364905881587858025730780805637107934603038463 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1322491919736642178397801270850104034808541882976242325377039443639413735228421778298011103148175568157832894985927855814106986648649656647708034693809496341141434849711032781 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS005G002082E2AtanValue : QI := ⟨((-493081189369 : Rat) / 1099511627776), ((-493081189367 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_8d9556070d63b8d6 : q11EdgeS005G002082E2AtanSeries.lo = N3.frac (-2349007677995943200044961917560889588454189287017710681727401732846330439290936112956813308677367131575825314460885239276963155617036275763357151818641681662929) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G002082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cdce78f04488998e : q11EdgeS005G002082E2AtanSeries.hi = N3.frac (-2349007677855324036595923334980946703268025461326874465169296695593249104806829900116575497009747505940504518946841193437538907978976020434061920610452770143279) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G002082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082E2AtanSeries_exact : atser q11EdgeS005G002082E2AtanRatio = q11EdgeS005G002082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G002082E2AtanRatio q11EdgeS005G002082E2AtanDown q11EdgeS005G002082E2AtanUp q11EdgeS005G002082E2AtanH0 q11EdgeS005G002082E2AtanP6 q11EdgeS005G002082E2AtanSeries
    q11EdgeS005G002082E2AtanDown_exact q11EdgeS005G002082E2AtanUp_exact q11EdgeS005G002082E2AtanH0_exact q11EdgeS005G002082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G002082E2AtanDown = N3.frac (-16706033321) (1099511627776) := by simp only [q11EdgeS005G002082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G002082E2AtanUp = N3.frac (-2088254165) (137438953472) := by simp only [q11EdgeS005G002082E2AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G002082E2AtanH0 = N3.frac (8946807385927919492733702905834555421080584720250891793101497114765600442295421973477648535755578524972606101282203337063893) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6c87290a759702fa
  have hBridge7 : q11EdgeS005G002082E2AtanP6 = N3.frac (472585203094272518260931925772926714694901974312280536453532967703036700473790600241144319733692326673531256795587189638241) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_982e619b9c470c3e
  have hInt8 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-16706033321 : Int) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : q11EdgeS005G002082E2AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-16706033321 : Int) * (8946807385927919492733702905834555421080584720250891793101497114765600442295421973477648535755578524972606101282203337063893 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-149465662305880729549814658124586608177793434162674861775519048734259482093559657214673174687059554749824388140228389773286790763978653 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G002082E2AtanDown * q11EdgeS005G002082E2AtanH0) = N3.frac (-149465662305880729549814658124586608177793434162674861775519048734259482093559657214673174687059554749824388140228389773286790763978653) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G002082E2AtanDown) = N3.frac (16706033321) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-16706033321) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (16706033321 : Int) * (472585203094272518260931925772926714694901974312280536453532967703036700473790600241144319733692326673531256795587189638241 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (7895024149904468994321709724475212375384092731689644701492476926618947951001042254805147640640941855770030264762087275857200081828361 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G002082E2AtanDown) * q11EdgeS005G002082E2AtanP6) = N3.frac (7895024149904468994321709724475212375384092731689644701492476926618947951001042254805147640640941855770030264762087275857200081828361) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (7895024149904468994321709724475212375384092731689644701492476926618947951001042254805147640640941855770030264762087275857200081828361 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (7895024149904468994321709724475212375384092731689644701492476926618947951001042254805147640640941855770030264762087275857200081828361 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G002082E2AtanDown) * q11EdgeS005G002082E2AtanP6) / (13 : Rat)) = N3.frac (7895024149904468994321709724475212375384092731689644701492476926618947951001042254805147640640941855770030264762087275857200081828361) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-149465662305880729549814658124586608177793434162674861775519048734259482093559657214673174687059554749824388140228389773286790763978653 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (7895024149904468994321709724475212375384092731689644701492476926618947951001042254805147640640941855770030264762087275857200081828361 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-2349007677995943200044961917560889588454189287017710681727401732846330439290936112956813308677367131575825314460885239276963155617036275763357151818641681662929 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G002082E2AtanDown * q11EdgeS005G002082E2AtanH0) - (((-q11EdgeS005G002082E2AtanDown) * q11EdgeS005G002082E2AtanP6) / (13 : Rat))) = N3.frac (-2349007677995943200044961917560889588454189287017710681727401732846330439290936112956813308677367131575825314460885239276963155617036275763357151818641681662929) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-149465662305880729549814658124586608177793434162674861775519048734259482093559657214673174687059554749824388140228389773286790763978653 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (7895024149904468994321709724475212375384092731689644701492476926618947951001042254805147640640941855770030264762087275857200081828361 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-2349007677995943200044907205043530750484058637569320068505640321083699830053154770091711839368066694352999514787735597549902669307301474498535461422074611121199 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G002082E2AtanDown * q11EdgeS005G002082E2AtanH0) + (((-q11EdgeS005G002082E2AtanDown) * q11EdgeS005G002082E2AtanP6) / (13 : Rat))) = N3.frac (-2349007677995943200044907205043530750484058637569320068505640321083699830053154770091711839368066694352999514787735597549902669307301474498535461422074611121199) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-2088254165 : Int) * 1099511627776 - (-16706033321 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := by decide +kernel
  have hBridge44 : (q11EdgeS005G002082E2AtanUp - q11EdgeS005G002082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-2349007677995943200044907205043530750484058637569320068505640321083699830053154770091711839368066694352999514787735597549902669307301474498535461422074611121199 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-2349007677855324036595923334980946703268025461326874465169296695593249104806829900116575497009747505940504518946841193437538907978976020434061920610452770143279 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G002082E2AtanDown * q11EdgeS005G002082E2AtanH0) + (((-q11EdgeS005G002082E2AtanDown) * q11EdgeS005G002082E2AtanP6) / (13 : Rat))) + (q11EdgeS005G002082E2AtanUp - q11EdgeS005G002082E2AtanDown)) = N3.frac (-2349007677855324036595923334980946703268025461326874465169296695593249104806829900116575497009747505940504518946841193437538907978976020434061920610452770143279) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G002082E2AtanSeries.lo = N3.frac (-2349007677995943200044961917560889588454189287017710681727401732846330439290936112956813308677367131575825314460885239276963155617036275763357151818641681662929) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8d9556070d63b8d6
  have hBridge53 : q11EdgeS005G002082E2AtanSeries.hi = N3.frac (-2349007677855324036595923334980946703268025461326874465169296695593249104806829900116575497009747505940504518946841193437538907978976020434061920610452770143279) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cdce78f04488998e
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-2349007677995943200044961917560889588454189287017710681727401732846330439290936112956813308677367131575825314460885239276963155617036275763357151818641681662929 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-2349007677995943200044961917560889588454189287017710681727401732846330439290936112956813308677367131575825314460885239276963155617036275763357151818641681662929 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G002082E2AtanDown * q11EdgeS005G002082E2AtanH0) - (((-q11EdgeS005G002082E2AtanDown) * q11EdgeS005G002082E2AtanP6) / (13 : Rat))) = q11EdgeS005G002082E2AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-2349007677855324036595923334980946703268025461326874465169296695593249104806829900116575497009747505940504518946841193437538907978976020434061920610452770143279 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-2349007677855324036595923334980946703268025461326874465169296695593249104806829900116575497009747505940504518946841193437538907978976020434061920610452770143279 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G002082E2AtanDown * q11EdgeS005G002082E2AtanH0) + (((-q11EdgeS005G002082E2AtanDown) * q11EdgeS005G002082E2AtanP6) / (13 : Rat))) + (q11EdgeS005G002082E2AtanUp - q11EdgeS005G002082E2AtanDown)) = q11EdgeS005G002082E2AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_bdcfdb13d37f5565 : q11EdgeS005G002082E2AtanShifted.lo = N3.frac (6612459598669800403516673305632181155937026690268198655455939263237145987603825255768873244926392926575101674997079154095912168292364905881587858025730780805637107934603038463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G002082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f7684da87afaaeba : q11EdgeS005G002082E2AtanShifted.hi = N3.frac (1322491919736642178397801270850104034808541882976242325377039443639413735228421778298011103148175568157832894985927855814106986648649656647708034693809496341141434849711032781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G002082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082E2AtanShifted_exact : atanS q11EdgeS005G002082E2AtanReduced = q11EdgeS005G002082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G002082E2AtanReduced q11EdgeS005G002082E2AtanRatio q11EdgeS005G002082E2AtanIndex q11EdgeS005G002082E2AtanSeries q11EdgeS005G002082E2AtanShifted
    q11EdgeS005G002082E2AtanIndex_exact q11EdgeS005G002082E2AtanRatio_exact q11EdgeS005G002082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G002082E2AtanSeries.lo = N3.frac (-2349007677995943200044961917560889588454189287017710681727401732846330439290936112956813308677367131575825314460885239276963155617036275763357151818641681662929) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8d9556070d63b8d6
  have hBridge9 : q11EdgeS005G002082E2AtanSeries.hi = N3.frac (-2349007677855324036595923334980946703268025461326874465169296695593249104806829900116575497009747505940504518946841193437538907978976020434061920610452770143279) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cdce78f04488998e
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-2349007677995943200044961917560889588454189287017710681727401732846330439290936112956813308677367131575825314460885239276963155617036275763357151818641681662929 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (6612459598669800403516673305632181155937026690268198655455939263237145987603825255768873244926392926575101674997079154095912168292364905881587858025730780805637107934603038463 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G002082E2AtanSeries.lo) = N3.frac (6612459598669800403516673305632181155937026690268198655455939263237145987603825255768873244926392926575101674997079154095912168292364905881587858025730780805637107934603038463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-2349007677855324036595923334980946703268025461326874465169296695593249104806829900116575497009747505940504518946841193437538907978976020434061920610452770143279 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (1322491919736642178397801270850104034808541882976242325377039443639413735228421778298011103148175568157832894985927855814106986648649656647708034693809496341141434849711032781 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G002082E2AtanSeries.hi) = N3.frac (1322491919736642178397801270850104034808541882976242325377039443639413735228421778298011103148175568157832894985927855814106986648649656647708034693809496341141434849711032781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G002082E2AtanShifted.lo = N3.frac (6612459598669800403516673305632181155937026690268198655455939263237145987603825255768873244926392926575101674997079154095912168292364905881587858025730780805637107934603038463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bdcfdb13d37f5565
  have hBridge21 : q11EdgeS005G002082E2AtanShifted.hi = N3.frac (1322491919736642178397801270850104034808541882976242325377039443639413735228421778298011103148175568157832894985927855814106986648649656647708034693809496341141434849711032781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f7684da87afaaeba
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (6612459598669800403516673305632181155937026690268198655455939263237145987603825255768873244926392926575101674997079154095912168292364905881587858025730780805637107934603038463 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (6612459598669800403516673305632181155937026690268198655455939263237145987603825255768873244926392926575101674997079154095912168292364905881587858025730780805637107934603038463 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G002082E2AtanSeries.lo) = q11EdgeS005G002082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (1322491919736642178397801270850104034808541882976242325377039443639413735228421778298011103148175568157832894985927855814106986648649656647708034693809496341141434849711032781 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (1322491919736642178397801270850104034808541882976242325377039443639413735228421778298011103148175568157832894985927855814106986648649656647708034693809496341141434849711032781 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G002082E2AtanSeries.hi) = q11EdgeS005G002082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G002082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_4ddb054af1d69e2e : q11EdgeS005G002082E2AtanPositive.lo = N3.frac (6612459598669800403516673305632181155937026690268198655455939263237145987603825255768873244926392926575101674997079154095912168292364905881587858025730780805637107934603038463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G002082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bb23682b6cf54805 : q11EdgeS005G002082E2AtanPositive.hi = N3.frac (1322491919736642178397801270850104034808541882976242325377039443639413735228421778298011103148175568157832894985927855814106986648649656647708034693809496341141434849711032781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G002082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082E2AtanPositive_exact : atanP q11EdgeS005G002082E2AtanMagnitude = q11EdgeS005G002082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G002082E2AtanMagnitude q11EdgeS005G002082E2AtanReduced q11EdgeS005G002082E2AtanShifted q11EdgeS005G002082E2AtanPositive
    q11EdgeS005G002082E2AtanReduced_exact q11EdgeS005G002082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G002082E2AtanMagnitude = N3.frac (261977843260558888271) (544481961637500000000) := by simp only [q11EdgeS005G002082E2AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (544481961637500000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (261977843260558888271 : Int) * 1 ≤ (1 : Int) * 544481961637500000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G002082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G002082E2AtanShifted.lo = N3.frac (6612459598669800403516673305632181155937026690268198655455939263237145987603825255768873244926392926575101674997079154095912168292364905881587858025730780805637107934603038463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bdcfdb13d37f5565
  have hBridge10 : q11EdgeS005G002082E2AtanShifted.hi = N3.frac (1322491919736642178397801270850104034808541882976242325377039443639413735228421778298011103148175568157832894985927855814106986648649656647708034693809496341141434849711032781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f7684da87afaaeba
  have hBridge11 : q11EdgeS005G002082E2AtanPositive.lo = N3.frac (6612459598669800403516673305632181155937026690268198655455939263237145987603825255768873244926392926575101674997079154095912168292364905881587858025730780805637107934603038463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4ddb054af1d69e2e
  have hBridge12 : q11EdgeS005G002082E2AtanPositive.hi = N3.frac (1322491919736642178397801270850104034808541882976242325377039443639413735228421778298011103148175568157832894985927855814106986648649656647708034693809496341141434849711032781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bb23682b6cf54805
  have hInt13 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (6612459598669800403516673305632181155937026690268198655455939263237145987603825255768873244926392926575101674997079154095912168292364905881587858025730780805637107934603038463 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (6612459598669800403516673305632181155937026690268198655455939263237145987603825255768873244926392926575101674997079154095912168292364905881587858025730780805637107934603038463 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G002082E2AtanShifted.lo = q11EdgeS005G002082E2AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt19 : (1322491919736642178397801270850104034808541882976242325377039443639413735228421778298011103148175568157832894985927855814106986648649656647708034693809496341141434849711032781 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (1322491919736642178397801270850104034808541882976242325377039443639413735228421778298011103148175568157832894985927855814106986648649656647708034693809496341141434849711032781 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G002082E2AtanShifted.hi = q11EdgeS005G002082E2AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G002082E2AtanValue_exact : atanI q11EdgeS005G002082E2AtanArgument = q11EdgeS005G002082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G002082E2AtanArgument q11EdgeS005G002082E2AtanMagnitude q11EdgeS005G002082E2AtanPositive q11EdgeS005G002082E2AtanValue
    q11EdgeS005G002082E2AtanMagnitude_exact q11EdgeS005G002082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G002082E2AtanArgument = N3.frac (-261977843260558888271) (544481961637500000000) := by simp only [q11EdgeS005G002082E2AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (544481961637500000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-261977843260558888271 : Int) * 1 < (0 : Int) * 544481961637500000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G002082E2AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G002082E2AtanPositive.lo = N3.frac (6612459598669800403516673305632181155937026690268198655455939263237145987603825255768873244926392926575101674997079154095912168292364905881587858025730780805637107934603038463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4ddb054af1d69e2e
  have hBridge10 : q11EdgeS005G002082E2AtanPositive.hi = N3.frac (1322491919736642178397801270850104034808541882976242325377039443639413735228421778298011103148175568157832894985927855814106986648649656647708034693809496341141434849711032781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bb23682b6cf54805
  have hBridge11 : (-q11EdgeS005G002082E2AtanPositive.hi) = N3.frac (-1322491919736642178397801270850104034808541882976242325377039443639413735228421778298011103148175568157832894985927855814106986648649656647708034693809496341141434849711032781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (1322491919736642178397801270850104034808541882976242325377039443639413735228421778298011103148175568157832894985927855814106986648649656647708034693809496341141434849711032781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt13 : (-493081189369 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (-1322491919736642178397801270850104034808541882976242325377039443639413735228421778298011103148175568157832894985927855814106986648649656647708034693809496341141434849711032781 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 216286881075192348779110101004671415679362463909260268182596054378095164955248965614689104020777915072040913359545410474278257141301492221242946869923740153968423736593874944 rfl
  have hInt14 : (-1322491919736642178397801270850104034808541882976242325377039443639413735228421778298011103148175568157832894985927855814106986648649656647708034693809496341141434849711032781 : Int) * 1099511627776 < ((-493081189369 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2732710717578441861915772496867312660552610355370936800662901139139711772225722340879648922155629140105192900370973457497925569280886658380500723635345098246031576263406125055 rfl
  have hBridge15 : (rdn (-q11EdgeS005G002082E2AtanPositive.hi)) = N3.frac (-493081189369) 1099511627776 := root129_rdn_cert (-493081189369 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G002082E2AtanPositive.lo) = N3.frac (-6612459598669800403516673305632181155937026690268198655455939263237145987603825255768873244926392926575101674997079154095912168292364905881587858025730780805637107934603038463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (6612459598669800403516673305632181155937026690268198655455939263237145987603825255768873244926392926575101674997079154095912168292364905881587858025730780805637107934603038463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((-493081189367 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (-6612459598669800403516673305632181155937026690268198655455939263237145987603825255768873244926392926575101674997079154095912168292364905881587858025730780805637107934603038463 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1081434421593984517171619078456185232293580111131311286466982422143939543851926562028120735721763163611441531982599695201995080478667651590865248745437434075607823151332851711 rfl
  have hInt19 : (-6612459598669800403516673305632181155937026690268198655455939263237145987603825255768873244926392926575101674997079154095912168292364905881587858025730780805637107934603038463 : Int) * 1099511627776 ≤ (-493081189367 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 13663553571674186536302793910903735148866283985269674057760503545445095142052929970443569395160272112274727536669994644659024051632273101417853103780906757924392176848667148288 rfl
  have hBridge20 : (rup (-q11EdgeS005G002082E2AtanPositive.lo)) = N3.frac (-493081189367) 1099511627776 := root129_rup_cert (-493081189367 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G002082E2AtanValue.lo = N3.frac (-493081189369) (1099511627776) := by simp only [q11EdgeS005G002082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G002082E2AtanValue.hi = N3.frac (-493081189367) (1099511627776) := by simp only [q11EdgeS005G002082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-493081189369 : Int) * 1099511627776 = (-493081189369 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G002082E2AtanPositive.hi)) = q11EdgeS005G002082E2AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-493081189367 : Int) * 1099511627776 = (-493081189367 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G002082E2AtanPositive.lo)) = q11EdgeS005G002082E2AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G002082E2 : EV := ⟨⟨((-19655544667 : Rat) / 274877906944), ((-19655544663 : Rat) / 274877906944)⟩, ⟨((445581943225 : Rat) / 2199023255552), ((222790971637 : Rat) / 1099511627776)⟩, ⟨((-493081189369 : Rat) / 1099511627776), ((-493081189367 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G002082E2AtU_exact : edge q11EdgeS005G002082E2U q11EdgeS005G002082Y = q11EdgeS005G002082E2 := by
  refine q11Edge082_exact q11EdgeS005G002082E2U q11EdgeS005G002082Y q11EdgeS005G002082E2LogArgument q11EdgeS005G002082E2AtanArgument q11EdgeS005G002082E2LogValue q11EdgeS005G002082E2AtanValue q11EdgeS005G002082E2
    q11EdgeS005G002082E2LogArgument_exact q11EdgeS005G002082E2AtanArgument_exact q11EdgeS005G002082E2LogValue_exact q11EdgeS005G002082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G002082E2U = N3.frac (-261977843260558888271) (493403098902687605000) := by simp only [q11EdgeS005G002082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (493403098902687605000 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-261977843260558888271 : Int) * 1 < (0 : Int) * 493403098902687605000 := by decide +kernel
  have hBridge19 : q11EdgeS005G002082E2U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (98680619780537521 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 98680619780537521 ≤ (108896392327500000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G002082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G002082E2LogValue.lo = N3.frac (445581943225) (1099511627776) := by simp only [q11EdgeS005G002082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G002082E2LogValue.hi = N3.frac (222790971637) (549755813888) := by simp only [q11EdgeS005G002082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (445581943225 : Int) * (2199023255552 : Int) = (445581943225 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082E2LogValue.lo) = N3.frac (445581943225) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (222790971637 : Int) * (1099511627776 : Int) = (222790971637 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082E2LogValue.hi) = N3.frac (222790971637) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G002082E2AtanValue.lo = N3.frac (-493081189369) (1099511627776) := by simp only [q11EdgeS005G002082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G002082E2AtanValue.hi = N3.frac (-493081189367) (1099511627776) := by simp only [q11EdgeS005G002082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((222790971637 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-876720656139 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082E2LogValue.hi) - (1 : Rat)) = N3.frac (-876720656139) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (493403098902687605000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (542502444424216767994768916480000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-261977843260558888271 : Int) * (-876720656139 : Int) * (542502444424216767994768916480000 : Int) = (229681386637277287664799511245669 : Int) * 493403098902687605000 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G002082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082E2LogValue.hi) - (1 : Rat))) = N3.frac (229681386637277287664799511245669) (542502444424216767994768916480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (98680619780537521 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (3390640277651354799967305728 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (108896392327500000 : Int) * (-493081189369 : Int) * (3390640277651354799967305728 : Int) = (-1677961332713654567698359375 : Int) * 98680619780537521 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G002082Y * q11EdgeS005G002082E2AtanValue.lo) = N3.frac (-1677961332713654567698359375) (3390640277651354799967305728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (542502444424216767994768916480000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (3390640277651354799967305728 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (542502444424216767994768916480000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((229681386637277287664799511245669 : Int) * 3390640277651354799967305728 + (-1677961332713654567698359375 : Int) * 542502444424216767994768916480000) * (542502444424216767994768916480000 : Int) = (-38792426596907443166937988754331 : Int) * 542502444424216767994768916480000 * 3390640277651354799967305728 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G002082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS005G002082Y * q11EdgeS005G002082E2AtanValue.lo)) = N3.frac (-38792426596907443166937988754331) (542502444424216767994768916480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((445581943225 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1753441312327 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082E2LogValue.lo) - (1 : Rat)) = N3.frac (-1753441312327) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (493403098902687605000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (1085004888848433535989537832960000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-261977843260558888271 : Int) * (-1753441312327 : Int) * (1085004888848433535989537832960000 : Int) = (459362773287391489649366408016617 : Int) * 493403098902687605000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G002082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082E2LogValue.lo) - (1 : Rat))) = N3.frac (459362773287391489649366408016617) (1085004888848433535989537832960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (98680619780537521 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (3390640277651354799967305728 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (108896392327500000 : Int) * (-493081189367 : Int) * (3390640277651354799967305728 : Int) = (-1677961332706848543177890625 : Int) * 98680619780537521 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G002082Y * q11EdgeS005G002082E2AtanValue.hi) = N3.frac (-1677961332706848543177890625) (3390640277651354799967305728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1085004888848433535989537832960000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (3390640277651354799967305728 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1085004888848433535989537832960000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((459362773287391489649366408016617 : Int) * 3390640277651354799967305728 + (-1677961332706848543177890625 : Int) * 1085004888848433535989537832960000) * (1085004888848433535989537832960000 : Int) = (-77584853178800044167558591983383 : Int) * 1085004888848433535989537832960000 * 3390640277651354799967305728 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G002082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS005G002082Y * q11EdgeS005G002082E2AtanValue.hi)) = N3.frac (-77584853178800044167558591983383) (1085004888848433535989537832960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (542502444424216767994768916480000 : Nat) := by decide +kernel
  have hInt79 : (-78622178668 : Int) * 542502444424216767994768916480000 ≤ (-38792426596907443166937988754331 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-38792426596907443166937988754331 : Int) * 1099511627776 < ((-78622178668 : Int)+1) * 542502444424216767994768916480000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G002082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS005G002082Y * q11EdgeS005G002082E2AtanValue.lo))) = N3.frac (-78622178668) 1099511627776 := root129_rdn_cert (-78622178668 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1085004888848433535989537832960000 : Nat) := by decide +kernel
  have hInt83 : ((-78622178652 : Int)-1) * 1085004888848433535989537832960000 < (-77584853178800044167558591983383 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-77584853178800044167558591983383 : Int) * 1099511627776 ≤ (-78622178652 : Int) * 1085004888848433535989537832960000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G002082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS005G002082Y * q11EdgeS005G002082E2AtanValue.hi))) = N3.frac (-78622178652) 1099511627776 := root129_rup_cert (-78622178652 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G002082E2.g.lo = N3.frac (-19655544667) (274877906944) := by simp only [q11EdgeS005G002082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-78622178668 : Int) * 274877906944 = (-19655544667 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G002082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS005G002082Y * q11EdgeS005G002082E2AtanValue.lo))) = q11EdgeS005G002082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G002082E2.g.hi = N3.frac (-19655544663) (274877906944) := by simp only [q11EdgeS005G002082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-78622178652 : Int) * 274877906944 = (-19655544663 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G002082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS005G002082Y * q11EdgeS005G002082E2AtanValue.hi))) = q11EdgeS005G002082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G002082E2.l.lo = N3.frac (445581943225) (2199023255552) := by simp only [q11EdgeS005G002082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (445581943225 : Int) * 2199023255552 = (445581943225 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082E2LogValue.lo) = q11EdgeS005G002082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G002082E2.l.hi = N3.frac (222790971637) (1099511627776) := by simp only [q11EdgeS005G002082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (222790971637 : Int) * 1099511627776 = (222790971637 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082E2LogValue.hi) = q11EdgeS005G002082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G002082E2.a.lo = N3.frac (-493081189369) (1099511627776) := by simp only [q11EdgeS005G002082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-493081189369 : Int) * 1099511627776 = (-493081189369 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G002082E2AtanValue.lo = q11EdgeS005G002082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G002082E2.a.hi = N3.frac (-493081189367) (1099511627776) := by simp only [q11EdgeS005G002082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-493081189367 : Int) * 1099511627776 = (-493081189367 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G002082E2AtanValue.hi = q11EdgeS005G002082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G002082E2_exact : edge (q11EdgeS005G002082X - 2) q11EdgeS005G002082Y = q11EdgeS005G002082E2 := by
  rw [q11EdgeS005G002082E2U_exact]
  exact q11EdgeS005G002082E2AtU_exact

end Li2Lean.P0.Q11Data
end
