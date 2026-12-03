/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G033.Coordinates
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

def q11EdgeS005G033082P05U : Rat := ((-95170125082800682654283 : Rat) / 99065182484198871102500)
def q11EdgeS005G033082P05LogArgument : Rat := ((10323346391939395893314393463765281670098244089 : Rat) / 9813910380627622814375953086935409565506250000)
def q11EdgeS005G033082P05AtanArgument : Rat := ((-95170125082800682654283 : Rat) / 35580804988975000000000)
theorem q11EdgeS005G033082P05U_exact : q11EdgeS005G033082X - pinnedEdge 5 = q11EdgeS005G033082P05U := by
  have hBridge1 : q11EdgeS005G033082X = N3.frac (-16976180818253340879191) (198130364968397742205000) := by simp only [q11EdgeS005G033082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (198130364968397742205000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (99065182484198871102500 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-16976180818253340879191 : Int) * 32 - (28 : Int) * 198130364968397742205000) * (99065182484198871102500 : Int) = (-95170125082800682654283 : Int) * 198130364968397742205000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G033082X - pinnedEdge 5) = N3.frac (-95170125082800682654283) (99065182484198871102500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G033082P05U = N3.frac (-95170125082800682654283) (99065182484198871102500) := by simp only [q11EdgeS005G033082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (99065182484198871102500 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (99065182484198871102500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-95170125082800682654283 : Int) * 99065182484198871102500 = (-95170125082800682654283 : Int) * 99065182484198871102500 := by decide +kernel
  have hBridge12 : (q11EdgeS005G033082X - pinnedEdge 5) = q11EdgeS005G033082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G033082P05LogArgument_exact : q11EdgeS005G033082P05U ^ 2 + q11EdgeS005G033082Y ^ 2 = q11EdgeS005G033082P05LogArgument := by
  have hBridge1 : q11EdgeS005G033082P05U = N3.frac (-95170125082800682654283) (99065182484198871102500) := by simp only [q11EdgeS005G033082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (99065182484198871102500 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (99065182484198871102500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (9813910380627622814375953086935409565506250000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-95170125082800682654283 : Int) * (-95170125082800682654283 : Int) * (9813910380627622814375953086935409565506250000 : Int) = (9057352708275927643442842838765281670098244089 : Int) * 99065182484198871102500 * 99065182484198871102500 := by decide +kernel
  have hBridge6 : (q11EdgeS005G033082P05U * q11EdgeS005G033082P05U) = N3.frac (9057352708275927643442842838765281670098244089) (9813910380627622814375953086935409565506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P05U ^ 2) = (q11EdgeS005G033082P05U * q11EdgeS005G033082P05U) := pow_two q11EdgeS005G033082P05U
  have hBridge8 : (q11EdgeS005G033082P05U ^ 2) = N3.frac (9057352708275927643442842838765281670098244089) (9813910380627622814375953086935409565506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082Y = N3.frac (14232321995590000000) (39626072993679548441) := by simp only [q11EdgeS005G033082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (39626072993679548441 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (39626072993679548441 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1570225660900419650300152493909665530481 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (14232321995590000000 : Int) * (14232321995590000000 : Int) * (1570225660900419650300152493909665530481 : Int) = (202558989386154919979448100000000000000 : Int) * 39626072993679548441 * 39626072993679548441 := by decide +kernel
  have hBridge14 : (q11EdgeS005G033082Y * q11EdgeS005G033082Y) = N3.frac (202558989386154919979448100000000000000) (1570225660900419650300152493909665530481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G033082Y ^ 2) = (q11EdgeS005G033082Y * q11EdgeS005G033082Y) := pow_two q11EdgeS005G033082Y
  have hBridge16 : (q11EdgeS005G033082Y ^ 2) = N3.frac (202558989386154919979448100000000000000) (1570225660900419650300152493909665530481) := hBridge15.trans hBridge14
  have hInt17 : (9813910380627622814375953086935409565506250000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1570225660900419650300152493909665530481 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (9813910380627622814375953086935409565506250000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((9057352708275927643442842838765281670098244089 : Int) * 1570225660900419650300152493909665530481 + (202558989386154919979448100000000000000 : Int) * 9813910380627622814375953086935409565506250000) * (9813910380627622814375953086935409565506250000 : Int) = (10323346391939395893314393463765281670098244089 : Int) * 9813910380627622814375953086935409565506250000 * 1570225660900419650300152493909665530481 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G033082P05U ^ 2) + (q11EdgeS005G033082Y ^ 2)) = N3.frac (10323346391939395893314393463765281670098244089) (9813910380627622814375953086935409565506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G033082P05LogArgument = N3.frac (10323346391939395893314393463765281670098244089) (9813910380627622814375953086935409565506250000) := by simp only [q11EdgeS005G033082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (9813910380627622814375953086935409565506250000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (9813910380627622814375953086935409565506250000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (10323346391939395893314393463765281670098244089 : Int) * 9813910380627622814375953086935409565506250000 = (10323346391939395893314393463765281670098244089 : Int) * 9813910380627622814375953086935409565506250000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G033082P05U ^ 2) + (q11EdgeS005G033082Y ^ 2)) = q11EdgeS005G033082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G033082P05AtanArgument_exact : q11EdgeS005G033082P05U / q11EdgeS005G033082Y = q11EdgeS005G033082P05AtanArgument := by
  have hBridge1 : q11EdgeS005G033082P05U = N3.frac (-95170125082800682654283) (99065182484198871102500) := by simp only [q11EdgeS005G033082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G033082Y = N3.frac (14232321995590000000) (39626072993679548441) := by simp only [q11EdgeS005G033082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (99065182484198871102500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (39626072993679548441 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (35580804988975000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (14232321995590000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-95170125082800682654283 : Int) * 39626072993679548441 * (35580804988975000000000 : Int) = (-95170125082800682654283 : Int) * 99065182484198871102500 * (14232321995590000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G033082P05U / q11EdgeS005G033082Y) = N3.frac (-95170125082800682654283) (35580804988975000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G033082P05AtanArgument = N3.frac (-95170125082800682654283) (35580804988975000000000) := by simp only [q11EdgeS005G033082P05AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (35580804988975000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (35580804988975000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-95170125082800682654283 : Int) * 35580804988975000000000 = (-95170125082800682654283 : Int) * 35580804988975000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G033082P05U / q11EdgeS005G033082Y) = q11EdgeS005G033082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G033082P05LogK : Int := 0
def q11EdgeS005G033082P05LogDown : Rat := ((1156586819653 : Rat) / 1099511627776)
def q11EdgeS005G033082P05LogUp : Rat := ((578293409827 : Rat) / 549755813888)
def q11EdgeS005G033082P05LogY : Rat := ((57075191877 : Rat) / 2256098447429)
theorem q11EdgeS005G033082P05LogK_exact : logRed q11EdgeS005G033082P05LogArgument = q11EdgeS005G033082P05LogK := by
  have hBridge1 : q11EdgeS005G033082P05LogArgument = N3.frac (10323346391939395893314393463765281670098244089) (9813910380627622814375953086935409565506250000) := by simp only [q11EdgeS005G033082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (9813910380627622814375953086935409565506250000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (3664564199737048808370927985613691848132638809 : Int) * 10323346391939395893314393463765281670098244089 + (-3854790205142100375235611004997621985482604713 : Int) * 9813910380627622814375953086935409565506250000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G033082P05LogArgument.num = (10323346391939395893314393463765281670098244089 : Int) ∧ q11EdgeS005G033082P05LogArgument.den = (9813910380627622814375953086935409565506250000 : Nat) := N3.canonical hInt2 (3664564199737048808370927985613691848132638809) (-3854790205142100375235611004997621985482604713) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 152 ≤ 10323346391939395893314393463765281670098244089 := by decide +kernel
  have hInt6 : (10323346391939395893314393463765281670098244089 : Nat) < 2 ^ (152 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 10323346391939395893314393463765281670098244089 = 152 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 152 ≤ 9813910380627622814375953086935409565506250000 := by decide +kernel
  have hInt9 : (9813910380627622814375953086935409565506250000 : Nat) < 2 ^ (152 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 9813910380627622814375953086935409565506250000 = 152 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (9813910380627622814375953086935409565506250000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (9813910380627622814375953086935409565506250000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (10323346391939395893314393463765281670098244089 : Int) * 1 * (9813910380627622814375953086935409565506250000 : Int) = (10323346391939395893314393463765281670098244089 : Int) * 9813910380627622814375953086935409565506250000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G033082P05LogArgument / pow2z (0 : Int)) = N3.frac (10323346391939395893314393463765281670098244089) (9813910380627622814375953086935409565506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (9813910380627622814375953086935409565506250000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (10323346391939395893314393463765281670098244089 : Int) * 3 ≤ (4 : Int) * 9813910380627622814375953086935409565506250000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G033082P05LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (9813910380627622814375953086935409565506250000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 9813910380627622814375953086935409565506250000 ≤ (10323346391939395893314393463765281670098244089 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G033082P05LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (152 : Int) - 152 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G033082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G033082P05LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 10323346391939395893314393463765281670098244089 : Int) - (Nat.log2 9813910380627622814375953086935409565506250000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G033082P05LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS005G033082P05LogDown_exact : rdn (q11EdgeS005G033082P05LogArgument / pow2z q11EdgeS005G033082P05LogK) = q11EdgeS005G033082P05LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G033082P05LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G033082P05LogK]
  have hBridge8 : pow2z q11EdgeS005G033082P05LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082P05LogArgument = N3.frac (10323346391939395893314393463765281670098244089) (9813910380627622814375953086935409565506250000) := by simp only [q11EdgeS005G033082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (9813910380627622814375953086935409565506250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (9813910380627622814375953086935409565506250000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (10323346391939395893314393463765281670098244089 : Int) * 1 * (9813910380627622814375953086935409565506250000 : Int) = (10323346391939395893314393463765281670098244089 : Int) * 9813910380627622814375953086935409565506250000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G033082P05LogArgument / pow2z q11EdgeS005G033082P05LogK) = N3.frac (10323346391939395893314393463765281670098244089) (9813910380627622814375953086935409565506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (9813910380627622814375953086935409565506250000 : Nat) := by decide +kernel
  have hInt17 : (1156586819653 : Int) * 9813910380627622814375953086935409565506250000 ≤ (10323346391939395893314393463765281670098244089 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (10323346391939395893314393463765281670098244089 : Int) * 1099511627776 < ((1156586819653 : Int)+1) * 9813910380627622814375953086935409565506250000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G033082P05LogArgument / pow2z q11EdgeS005G033082P05LogK)) = N3.frac (1156586819653) 1099511627776 := root129_rdn_cert (1156586819653 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G033082P05LogDown = N3.frac (1156586819653) (1099511627776) := by simp only [q11EdgeS005G033082P05LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1156586819653 : Int) * 1099511627776 = (1156586819653 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G033082P05LogArgument / pow2z q11EdgeS005G033082P05LogK)) = q11EdgeS005G033082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G033082P05LogUp_exact : rup (q11EdgeS005G033082P05LogArgument / pow2z q11EdgeS005G033082P05LogK) = q11EdgeS005G033082P05LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G033082P05LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G033082P05LogK]
  have hBridge8 : pow2z q11EdgeS005G033082P05LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082P05LogArgument = N3.frac (10323346391939395893314393463765281670098244089) (9813910380627622814375953086935409565506250000) := by simp only [q11EdgeS005G033082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (9813910380627622814375953086935409565506250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (9813910380627622814375953086935409565506250000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (10323346391939395893314393463765281670098244089 : Int) * 1 * (9813910380627622814375953086935409565506250000 : Int) = (10323346391939395893314393463765281670098244089 : Int) * 9813910380627622814375953086935409565506250000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G033082P05LogArgument / pow2z q11EdgeS005G033082P05LogK) = N3.frac (10323346391939395893314393463765281670098244089) (9813910380627622814375953086935409565506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (9813910380627622814375953086935409565506250000 : Nat) := by decide +kernel
  have hInt17 : ((1156586819654 : Int)-1) * 9813910380627622814375953086935409565506250000 < (10323346391939395893314393463765281670098244089 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (10323346391939395893314393463765281670098244089 : Int) * 1099511627776 ≤ (1156586819654 : Int) * 9813910380627622814375953086935409565506250000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G033082P05LogArgument / pow2z q11EdgeS005G033082P05LogK)) = N3.frac (1156586819654) 1099511627776 := root129_rup_cert (1156586819654 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G033082P05LogUp = N3.frac (578293409827) (549755813888) := by simp only [q11EdgeS005G033082P05LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1156586819654 : Int) * 549755813888 = (578293409827 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G033082P05LogArgument / pow2z q11EdgeS005G033082P05LogK)) = q11EdgeS005G033082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G033082P05LogY_exact : logCoordinate q11EdgeS005G033082P05LogDown = q11EdgeS005G033082P05LogY := by
  have hBridge1 : q11EdgeS005G033082P05LogDown = N3.frac (1156586819653) (1099511627776) := by simp only [q11EdgeS005G033082P05LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1156586819653 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (57075191877 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G033082P05LogDown - (1 : Rat)) = N3.frac (57075191877) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1156586819653 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2256098447429 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G033082P05LogDown + (1 : Rat)) = N3.frac (2256098447429) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2256098447429 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2256098447429 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (57075191877 : Int) * 1099511627776 * (2256098447429 : Int) = (57075191877 : Int) * 1099511627776 * (2256098447429 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G033082P05LogDown - (1 : Rat)) / (q11EdgeS005G033082P05LogDown + (1 : Rat))) = N3.frac (57075191877) (2256098447429) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G033082P05LogDown = ((q11EdgeS005G033082P05LogDown - (1 : Rat)) / (q11EdgeS005G033082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G033082P05LogDown = N3.frac (57075191877) (2256098447429) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G033082P05LogY = N3.frac (57075191877) (2256098447429) := by simp only [q11EdgeS005G033082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2256098447429 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2256098447429 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (57075191877 : Int) * 2256098447429 = (57075191877 : Int) * 2256098447429 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G033082P05LogDown = q11EdgeS005G033082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G033082P05LogH0 : Rat := ((119602755634175718807261904925681372066947794862924448580421888343119623590316100433797122588292685731674122583971817485653892 : Rat) / 119577236100385991347195146333656034003742056238717521588748381872655106116112842710304512225626229290099574683146196159217035)
def q11EdgeS005G033082P05LogH1 : Rat := ((23501697416537466502051020538020866052812957254301355705043226850693943985080861200670520157369195299 : Rat) / 70478016394759815150130751712870826019065855208212193391508937755599545939576484589249694577858904905)
def q11EdgeS005G033082P05LogH2 : Rat := ((923517028001144806233213229451710808298858400268163552892271934976240509472 : Rat) / 4615474164488105176172193506556428120792345077530610217355018373311200962235)
def q11EdgeS005G033082P05LogH3 : Rat := ((25920801572410815072079695842288947751583794299445 : Rat) / 181355289374810480243501807564161877485383531551767)
def q11EdgeS005G033082P05LogH4 : Rat := ((5092645495196104940441692 : Rat) / 45809821840423898490390369)
def q11EdgeS005G033082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G033082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G033082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G033082P05LogP1 : Rat := ((3257577527796366783129 : Rat) / 5089980204491544276710041)
def q11EdgeS005G033082P05LogP2 : Rat := ((10611811349603888801574826337237231719030641 : Rat) / 25907898482115782891928829652023125355054790221681)
def q11EdgeS005G033082P05LogP3 : Rat := ((34568798181684062579472977398410500754978234275418401343352855689 : Rat) / 131870690413945862176348385901612232022638430786588863353000524951748598921)
def q11EdgeS005G033082P05LogP4 : Rat := ((112610540119581907877536184081063793699189523233800155000700354002098266995204696870881 : Rat) / 671219203759617287144102397265436438276817668649639937061989883386662342281680805611901853122465761)
def q11EdgeS005G033082P05LogP5 : Rat := ((366837564886561209319096780348670475606778741352728211451598777258149149067927155094546083607222074242166649 : Rat) / 3416492460011028324205575609533029542964058749677643473964239482075860174746081220294414635017892265431416419518462747406201)
def q11EdgeS005G033082P05LogP6 : Rat := ((1195001807726003351267419199670289285099135926343021852360767916678380763346914537552750719435498052404336555187450087791259664721 : Rat) / 17389878990250753107031103471384167558332649335503517645695274101157081711734170370640155355612653621203363657549759250434918822583064756086522364241)
theorem q11EdgeS005G033082P05LogH6_exact : hsum (q11EdgeS005G033082P05LogY ^ 2) 6 0 = q11EdgeS005G033082P05LogH6 := by
  have hBridge1 : q11EdgeS005G033082P05LogY = N3.frac (57075191877) (2256098447429) := by simp only [q11EdgeS005G033082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2256098447429 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2256098447429 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5089980204491544276710041 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (57075191877 : Int) * (57075191877 : Int) * (5089980204491544276710041 : Int) = (3257577527796366783129 : Int) * 2256098447429 * 2256098447429 := by decide +kernel
  have hBridge6 : (q11EdgeS005G033082P05LogY * q11EdgeS005G033082P05LogY) = N3.frac (3257577527796366783129) (5089980204491544276710041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P05LogY ^ 2) = (q11EdgeS005G033082P05LogY * q11EdgeS005G033082P05LogY) := pow_two q11EdgeS005G033082P05LogY
  have hBridge8 : (q11EdgeS005G033082P05LogY ^ 2) = N3.frac (3257577527796366783129) (5089980204491544276710041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082P05LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G033082P05LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G033082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G033082P05LogH5_exact : hsum (q11EdgeS005G033082P05LogY ^ 2) 5 1 = q11EdgeS005G033082P05LogH5 := by
  have hBridge1 : q11EdgeS005G033082P05LogY = N3.frac (57075191877) (2256098447429) := by simp only [q11EdgeS005G033082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2256098447429 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2256098447429 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5089980204491544276710041 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (57075191877 : Int) * (57075191877 : Int) * (5089980204491544276710041 : Int) = (3257577527796366783129 : Int) * 2256098447429 * 2256098447429 := by decide +kernel
  have hBridge6 : (q11EdgeS005G033082P05LogY * q11EdgeS005G033082P05LogY) = N3.frac (3257577527796366783129) (5089980204491544276710041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P05LogY ^ 2) = (q11EdgeS005G033082P05LogY * q11EdgeS005G033082P05LogY) := pow_two q11EdgeS005G033082P05LogY
  have hBridge8 : (q11EdgeS005G033082P05LogY ^ 2) = N3.frac (3257577527796366783129) (5089980204491544276710041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082P05LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G033082P05LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G033082P05LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G033082P05LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5089980204491544276710041 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3257577527796366783129 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5089980204491544276710041 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G033082P05LogY ^ 2) * q11EdgeS005G033082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G033082P05LogY ^ 2) * q11EdgeS005G033082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G033082P05LogY ^ 2) * q11EdgeS005G033082P05LogH6)) = q11EdgeS005G033082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G033082P05LogY ^ 2) 5 0 q11EdgeS005G033082P05LogH6 q11EdgeS005G033082P05LogH5 q11EdgeS005G033082P05LogH6_exact hBridge32
theorem q11EdgeS005G033082P05LogH4_exact : hsum (q11EdgeS005G033082P05LogY ^ 2) 4 2 = q11EdgeS005G033082P05LogH4 := by
  have hBridge1 : q11EdgeS005G033082P05LogY = N3.frac (57075191877) (2256098447429) := by simp only [q11EdgeS005G033082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2256098447429 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2256098447429 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5089980204491544276710041 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (57075191877 : Int) * (57075191877 : Int) * (5089980204491544276710041 : Int) = (3257577527796366783129 : Int) * 2256098447429 * 2256098447429 := by decide +kernel
  have hBridge6 : (q11EdgeS005G033082P05LogY * q11EdgeS005G033082P05LogY) = N3.frac (3257577527796366783129) (5089980204491544276710041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P05LogY ^ 2) = (q11EdgeS005G033082P05LogY * q11EdgeS005G033082P05LogY) := pow_two q11EdgeS005G033082P05LogY
  have hBridge8 : (q11EdgeS005G033082P05LogY ^ 2) = N3.frac (3257577527796366783129) (5089980204491544276710041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082P05LogH4 = N3.frac (5092645495196104940441692) (45809821840423898490390369) := by simp only [q11EdgeS005G033082P05LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G033082P05LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G033082P05LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5089980204491544276710041 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (5089980204491544276710041 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3257577527796366783129 : Int) * (1 : Int) * (5089980204491544276710041 : Int) = (296143411617851525739 : Int) * 5089980204491544276710041 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G033082P05LogY ^ 2) * q11EdgeS005G033082P05LogH5) = N3.frac (296143411617851525739) (5089980204491544276710041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (5089980204491544276710041 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (45809821840423898490390369 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 5089980204491544276710041 + (296143411617851525739 : Int) * 9) * (45809821840423898490390369 : Int) = (5092645495196104940441692 : Int) * 9 * 5089980204491544276710041 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G033082P05LogY ^ 2) * q11EdgeS005G033082P05LogH5)) = N3.frac (5092645495196104940441692) (45809821840423898490390369) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (45809821840423898490390369 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (45809821840423898490390369 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5092645495196104940441692 : Int) * 45809821840423898490390369 = (5092645495196104940441692 : Int) * 45809821840423898490390369 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G033082P05LogY ^ 2) * q11EdgeS005G033082P05LogH5)) = q11EdgeS005G033082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G033082P05LogY ^ 2) 4 1 q11EdgeS005G033082P05LogH5 q11EdgeS005G033082P05LogH4 q11EdgeS005G033082P05LogH5_exact hBridge32
theorem q11EdgeS005G033082P05LogH3_exact : hsum (q11EdgeS005G033082P05LogY ^ 2) 3 3 = q11EdgeS005G033082P05LogH3 := by
  have hBridge1 : q11EdgeS005G033082P05LogY = N3.frac (57075191877) (2256098447429) := by simp only [q11EdgeS005G033082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2256098447429 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2256098447429 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5089980204491544276710041 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (57075191877 : Int) * (57075191877 : Int) * (5089980204491544276710041 : Int) = (3257577527796366783129 : Int) * 2256098447429 * 2256098447429 := by decide +kernel
  have hBridge6 : (q11EdgeS005G033082P05LogY * q11EdgeS005G033082P05LogY) = N3.frac (3257577527796366783129) (5089980204491544276710041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P05LogY ^ 2) = (q11EdgeS005G033082P05LogY * q11EdgeS005G033082P05LogY) := pow_two q11EdgeS005G033082P05LogY
  have hBridge8 : (q11EdgeS005G033082P05LogY ^ 2) = N3.frac (3257577527796366783129) (5089980204491544276710041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082P05LogH3 = N3.frac (25920801572410815072079695842288947751583794299445) (181355289374810480243501807564161877485383531551767) := by simp only [q11EdgeS005G033082P05LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G033082P05LogH4 = N3.frac (5092645495196104940441692) (45809821840423898490390369) := by simp only [q11EdgeS005G033082P05LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5089980204491544276710041 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (45809821840423898490390369 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (25907898482115782891928829652023125355054790221681 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3257577527796366783129 : Int) * (5092645495196104940441692 : Int) * (25907898482115782891928829652023125355054790221681 : Int) = (1843298613576025735838027180831770932714868252 : Int) * 5089980204491544276710041 * 45809821840423898490390369 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G033082P05LogY ^ 2) * q11EdgeS005G033082P05LogH4) = N3.frac (1843298613576025735838027180831770932714868252) (25907898482115782891928829652023125355054790221681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (25907898482115782891928829652023125355054790221681 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (181355289374810480243501807564161877485383531551767 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 25907898482115782891928829652023125355054790221681 + (1843298613576025735838027180831770932714868252 : Int) * 7) * (181355289374810480243501807564161877485383531551767 : Int) = (25920801572410815072079695842288947751583794299445 : Int) * 7 * 25907898482115782891928829652023125355054790221681 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G033082P05LogY ^ 2) * q11EdgeS005G033082P05LogH4)) = N3.frac (25920801572410815072079695842288947751583794299445) (181355289374810480243501807564161877485383531551767) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (181355289374810480243501807564161877485383531551767 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (181355289374810480243501807564161877485383531551767 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (25920801572410815072079695842288947751583794299445 : Int) * 181355289374810480243501807564161877485383531551767 = (25920801572410815072079695842288947751583794299445 : Int) * 181355289374810480243501807564161877485383531551767 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G033082P05LogY ^ 2) * q11EdgeS005G033082P05LogH4)) = q11EdgeS005G033082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G033082P05LogY ^ 2) 3 2 q11EdgeS005G033082P05LogH4 q11EdgeS005G033082P05LogH3 q11EdgeS005G033082P05LogH4_exact hBridge32
theorem q11EdgeS005G033082P05LogH2_exact : hsum (q11EdgeS005G033082P05LogY ^ 2) 2 4 = q11EdgeS005G033082P05LogH2 := by
  have hBridge1 : q11EdgeS005G033082P05LogY = N3.frac (57075191877) (2256098447429) := by simp only [q11EdgeS005G033082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2256098447429 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2256098447429 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5089980204491544276710041 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (57075191877 : Int) * (57075191877 : Int) * (5089980204491544276710041 : Int) = (3257577527796366783129 : Int) * 2256098447429 * 2256098447429 := by decide +kernel
  have hBridge6 : (q11EdgeS005G033082P05LogY * q11EdgeS005G033082P05LogY) = N3.frac (3257577527796366783129) (5089980204491544276710041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P05LogY ^ 2) = (q11EdgeS005G033082P05LogY * q11EdgeS005G033082P05LogY) := pow_two q11EdgeS005G033082P05LogY
  have hBridge8 : (q11EdgeS005G033082P05LogY ^ 2) = N3.frac (3257577527796366783129) (5089980204491544276710041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082P05LogH2 = N3.frac (923517028001144806233213229451710808298858400268163552892271934976240509472) (4615474164488105176172193506556428120792345077530610217355018373311200962235) := by simp only [q11EdgeS005G033082P05LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G033082P05LogH3 = N3.frac (25920801572410815072079695842288947751583794299445) (181355289374810480243501807564161877485383531551767) := by simp only [q11EdgeS005G033082P05LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5089980204491544276710041 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (181355289374810480243501807564161877485383531551767 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (923094832897621035234438701311285624158469015506122043471003674662240192447 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3257577527796366783129 : Int) * (25920801572410815072079695842288947751583794299445 : Int) * (923094832897621035234438701311285624158469015506122043471003674662240192447 : Int) = (84439020704754199754905628085036828077876952408301884253652062800063405 : Int) * 5089980204491544276710041 * 181355289374810480243501807564161877485383531551767 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G033082P05LogY ^ 2) * q11EdgeS005G033082P05LogH3) = N3.frac (84439020704754199754905628085036828077876952408301884253652062800063405) (923094832897621035234438701311285624158469015506122043471003674662240192447) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (923094832897621035234438701311285624158469015506122043471003674662240192447 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (4615474164488105176172193506556428120792345077530610217355018373311200962235 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 923094832897621035234438701311285624158469015506122043471003674662240192447 + (84439020704754199754905628085036828077876952408301884253652062800063405 : Int) * 5) * (4615474164488105176172193506556428120792345077530610217355018373311200962235 : Int) = (923517028001144806233213229451710808298858400268163552892271934976240509472 : Int) * 5 * 923094832897621035234438701311285624158469015506122043471003674662240192447 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G033082P05LogY ^ 2) * q11EdgeS005G033082P05LogH3)) = N3.frac (923517028001144806233213229451710808298858400268163552892271934976240509472) (4615474164488105176172193506556428120792345077530610217355018373311200962235) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4615474164488105176172193506556428120792345077530610217355018373311200962235 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4615474164488105176172193506556428120792345077530610217355018373311200962235 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (923517028001144806233213229451710808298858400268163552892271934976240509472 : Int) * 4615474164488105176172193506556428120792345077530610217355018373311200962235 = (923517028001144806233213229451710808298858400268163552892271934976240509472 : Int) * 4615474164488105176172193506556428120792345077530610217355018373311200962235 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G033082P05LogY ^ 2) * q11EdgeS005G033082P05LogH3)) = q11EdgeS005G033082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G033082P05LogY ^ 2) 2 3 q11EdgeS005G033082P05LogH3 q11EdgeS005G033082P05LogH2 q11EdgeS005G033082P05LogH3_exact hBridge32
theorem q11EdgeS005G033082P05LogH1_exact : hsum (q11EdgeS005G033082P05LogY ^ 2) 1 5 = q11EdgeS005G033082P05LogH1 := by
  have hBridge1 : q11EdgeS005G033082P05LogY = N3.frac (57075191877) (2256098447429) := by simp only [q11EdgeS005G033082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2256098447429 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2256098447429 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5089980204491544276710041 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (57075191877 : Int) * (57075191877 : Int) * (5089980204491544276710041 : Int) = (3257577527796366783129 : Int) * 2256098447429 * 2256098447429 := by decide +kernel
  have hBridge6 : (q11EdgeS005G033082P05LogY * q11EdgeS005G033082P05LogY) = N3.frac (3257577527796366783129) (5089980204491544276710041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P05LogY ^ 2) = (q11EdgeS005G033082P05LogY * q11EdgeS005G033082P05LogY) := pow_two q11EdgeS005G033082P05LogY
  have hBridge8 : (q11EdgeS005G033082P05LogY ^ 2) = N3.frac (3257577527796366783129) (5089980204491544276710041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082P05LogH1 = N3.frac (23501697416537466502051020538020866052812957254301355705043226850693943985080861200670520157369195299) (70478016394759815150130751712870826019065855208212193391508937755599545939576484589249694577858904905) := by simp only [q11EdgeS005G033082P05LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G033082P05LogH2 = N3.frac (923517028001144806233213229451710808298858400268163552892271934976240509472) (4615474164488105176172193506556428120792345077530610217355018373311200962235) := by simp only [q11EdgeS005G033082P05LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5089980204491544276710041 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4615474164488105176172193506556428120792345077530610217355018373311200962235 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (23492672131586605050043583904290275339688618402737397797169645918533181979858828196416564859286301635 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3257577527796366783129 : Int) * (923517028001144806233213229451710808298858400268163552892271934976240509472 : Int) * (23492672131586605050043583904290275339688618402737397797169645918533181979858828196416564859286301635 : Int) = (3008428316953817335812211243530237708112950521319302624526977386920668407344334751318432694297888 : Int) * 5089980204491544276710041 * 4615474164488105176172193506556428120792345077530610217355018373311200962235 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G033082P05LogY ^ 2) * q11EdgeS005G033082P05LogH2) = N3.frac (3008428316953817335812211243530237708112950521319302624526977386920668407344334751318432694297888) (23492672131586605050043583904290275339688618402737397797169645918533181979858828196416564859286301635) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (23492672131586605050043583904290275339688618402737397797169645918533181979858828196416564859286301635 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (70478016394759815150130751712870826019065855208212193391508937755599545939576484589249694577858904905 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 23492672131586605050043583904290275339688618402737397797169645918533181979858828196416564859286301635 + (3008428316953817335812211243530237708112950521319302624526977386920668407344334751318432694297888 : Int) * 3) * (70478016394759815150130751712870826019065855208212193391508937755599545939576484589249694577858904905 : Int) = (23501697416537466502051020538020866052812957254301355705043226850693943985080861200670520157369195299 : Int) * 3 * 23492672131586605050043583904290275339688618402737397797169645918533181979858828196416564859286301635 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G033082P05LogY ^ 2) * q11EdgeS005G033082P05LogH2)) = N3.frac (23501697416537466502051020538020866052812957254301355705043226850693943985080861200670520157369195299) (70478016394759815150130751712870826019065855208212193391508937755599545939576484589249694577858904905) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (70478016394759815150130751712870826019065855208212193391508937755599545939576484589249694577858904905 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (70478016394759815150130751712870826019065855208212193391508937755599545939576484589249694577858904905 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (23501697416537466502051020538020866052812957254301355705043226850693943985080861200670520157369195299 : Int) * 70478016394759815150130751712870826019065855208212193391508937755599545939576484589249694577858904905 = (23501697416537466502051020538020866052812957254301355705043226850693943985080861200670520157369195299 : Int) * 70478016394759815150130751712870826019065855208212193391508937755599545939576484589249694577858904905 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G033082P05LogY ^ 2) * q11EdgeS005G033082P05LogH2)) = q11EdgeS005G033082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G033082P05LogY ^ 2) 1 4 q11EdgeS005G033082P05LogH2 q11EdgeS005G033082P05LogH1 q11EdgeS005G033082P05LogH2_exact hBridge32
theorem q11EdgeS005G033082P05LogH0_exact : hsum (q11EdgeS005G033082P05LogY ^ 2) 0 6 = q11EdgeS005G033082P05LogH0 := by
  have hBridge1 : q11EdgeS005G033082P05LogY = N3.frac (57075191877) (2256098447429) := by simp only [q11EdgeS005G033082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2256098447429 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2256098447429 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5089980204491544276710041 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (57075191877 : Int) * (57075191877 : Int) * (5089980204491544276710041 : Int) = (3257577527796366783129 : Int) * 2256098447429 * 2256098447429 := by decide +kernel
  have hBridge6 : (q11EdgeS005G033082P05LogY * q11EdgeS005G033082P05LogY) = N3.frac (3257577527796366783129) (5089980204491544276710041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P05LogY ^ 2) = (q11EdgeS005G033082P05LogY * q11EdgeS005G033082P05LogY) := pow_two q11EdgeS005G033082P05LogY
  have hBridge8 : (q11EdgeS005G033082P05LogY ^ 2) = N3.frac (3257577527796366783129) (5089980204491544276710041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082P05LogH0 = N3.frac (119602755634175718807261904925681372066947794862924448580421888343119623590316100433797122588292685731674122583971817485653892) (119577236100385991347195146333656034003742056238717521588748381872655106116112842710304512225626229290099574683146196159217035) := by simp only [q11EdgeS005G033082P05LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G033082P05LogH1 = N3.frac (23501697416537466502051020538020866052812957254301355705043226850693943985080861200670520157369195299) (70478016394759815150130751712870826019065855208212193391508937755599545939576484589249694577858904905) := by simp only [q11EdgeS005G033082P05LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5089980204491544276710041 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (70478016394759815150130751712870826019065855208212193391508937755599545939576484589249694577858904905 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (119577236100385991347195146333656034003742056238717521588748381872655106116112842710304512225626229290099574683146196159217035 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3257577527796366783129 : Int) * (23501697416537466502051020538020866052812957254301355705043226850693943985080861200670520157369195299 : Int) * (119577236100385991347195146333656034003742056238717521588748381872655106116112842710304512225626229290099574683146196159217035 : Int) = (25519533789727460066758592025338063205738624206926991673506470464517474203257723492610362666456441574547900825621326436857 : Int) * 5089980204491544276710041 * 70478016394759815150130751712870826019065855208212193391508937755599545939576484589249694577858904905 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G033082P05LogY ^ 2) * q11EdgeS005G033082P05LogH1) = N3.frac (25519533789727460066758592025338063205738624206926991673506470464517474203257723492610362666456441574547900825621326436857) (119577236100385991347195146333656034003742056238717521588748381872655106116112842710304512225626229290099574683146196159217035) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (119577236100385991347195146333656034003742056238717521588748381872655106116112842710304512225626229290099574683146196159217035 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (119577236100385991347195146333656034003742056238717521588748381872655106116112842710304512225626229290099574683146196159217035 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 119577236100385991347195146333656034003742056238717521588748381872655106116112842710304512225626229290099574683146196159217035 + (25519533789727460066758592025338063205738624206926991673506470464517474203257723492610362666456441574547900825621326436857 : Int) * 1) * (119577236100385991347195146333656034003742056238717521588748381872655106116112842710304512225626229290099574683146196159217035 : Int) = (119602755634175718807261904925681372066947794862924448580421888343119623590316100433797122588292685731674122583971817485653892 : Int) * 1 * 119577236100385991347195146333656034003742056238717521588748381872655106116112842710304512225626229290099574683146196159217035 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G033082P05LogY ^ 2) * q11EdgeS005G033082P05LogH1)) = N3.frac (119602755634175718807261904925681372066947794862924448580421888343119623590316100433797122588292685731674122583971817485653892) (119577236100385991347195146333656034003742056238717521588748381872655106116112842710304512225626229290099574683146196159217035) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (119577236100385991347195146333656034003742056238717521588748381872655106116112842710304512225626229290099574683146196159217035 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (119577236100385991347195146333656034003742056238717521588748381872655106116112842710304512225626229290099574683146196159217035 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (119602755634175718807261904925681372066947794862924448580421888343119623590316100433797122588292685731674122583971817485653892 : Int) * 119577236100385991347195146333656034003742056238717521588748381872655106116112842710304512225626229290099574683146196159217035 = (119602755634175718807261904925681372066947794862924448580421888343119623590316100433797122588292685731674122583971817485653892 : Int) * 119577236100385991347195146333656034003742056238717521588748381872655106116112842710304512225626229290099574683146196159217035 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G033082P05LogY ^ 2) * q11EdgeS005G033082P05LogH1)) = q11EdgeS005G033082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G033082P05LogY ^ 2) 0 5 q11EdgeS005G033082P05LogH1 q11EdgeS005G033082P05LogH0 q11EdgeS005G033082P05LogH1_exact hBridge32
theorem q11EdgeS005G033082P05LogP0_exact : (q11EdgeS005G033082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G033082P05LogP0 := by
  have hBridge1 : q11EdgeS005G033082P05LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G033082P05LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G033082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G033082P05LogP1_exact : (q11EdgeS005G033082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G033082P05LogP1 := by
  have hBridge1 : q11EdgeS005G033082P05LogP1 = N3.frac (3257577527796366783129) (5089980204491544276710041) := by simp only [q11EdgeS005G033082P05LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G033082P05LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G033082P05LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G033082P05LogY = N3.frac (57075191877) (2256098447429) := by simp only [q11EdgeS005G033082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2256098447429 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2256098447429 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5089980204491544276710041 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (57075191877 : Int) * (57075191877 : Int) * (5089980204491544276710041 : Int) = (3257577527796366783129 : Int) * 2256098447429 * 2256098447429 := by decide +kernel
  have hBridge8 : (q11EdgeS005G033082P05LogY * q11EdgeS005G033082P05LogY) = N3.frac (3257577527796366783129) (5089980204491544276710041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082P05LogY ^ 2) = (q11EdgeS005G033082P05LogY * q11EdgeS005G033082P05LogY) := pow_two q11EdgeS005G033082P05LogY
  have hBridge10 : (q11EdgeS005G033082P05LogY ^ 2) = N3.frac (3257577527796366783129) (5089980204491544276710041) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5089980204491544276710041 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5089980204491544276710041 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (3257577527796366783129 : Int) * (5089980204491544276710041 : Int) = (3257577527796366783129 : Int) * 1 * 5089980204491544276710041 := by decide +kernel
  have hBridge15 : (q11EdgeS005G033082P05LogP0 * (q11EdgeS005G033082P05LogY ^ 2)) = N3.frac (3257577527796366783129) (5089980204491544276710041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5089980204491544276710041 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5089980204491544276710041 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3257577527796366783129 : Int) * 5089980204491544276710041 = (3257577527796366783129 : Int) * 5089980204491544276710041 := by decide +kernel
  have hBridge19 : (q11EdgeS005G033082P05LogP0 * (q11EdgeS005G033082P05LogY ^ 2)) = q11EdgeS005G033082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082P05LogY ^ 2) 0 q11EdgeS005G033082P05LogP0 q11EdgeS005G033082P05LogP1 q11EdgeS005G033082P05LogP0_exact hBridge19
theorem q11EdgeS005G033082P05LogP2_exact : (q11EdgeS005G033082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G033082P05LogP2 := by
  have hBridge1 : q11EdgeS005G033082P05LogP2 = N3.frac (10611811349603888801574826337237231719030641) (25907898482115782891928829652023125355054790221681) := by simp only [q11EdgeS005G033082P05LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G033082P05LogP1 = N3.frac (3257577527796366783129) (5089980204491544276710041) := by simp only [q11EdgeS005G033082P05LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G033082P05LogY = N3.frac (57075191877) (2256098447429) := by simp only [q11EdgeS005G033082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2256098447429 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2256098447429 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5089980204491544276710041 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (57075191877 : Int) * (57075191877 : Int) * (5089980204491544276710041 : Int) = (3257577527796366783129 : Int) * 2256098447429 * 2256098447429 := by decide +kernel
  have hBridge8 : (q11EdgeS005G033082P05LogY * q11EdgeS005G033082P05LogY) = N3.frac (3257577527796366783129) (5089980204491544276710041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082P05LogY ^ 2) = (q11EdgeS005G033082P05LogY * q11EdgeS005G033082P05LogY) := pow_two q11EdgeS005G033082P05LogY
  have hBridge10 : (q11EdgeS005G033082P05LogY ^ 2) = N3.frac (3257577527796366783129) (5089980204491544276710041) := hBridge9.trans hBridge8
  have hInt11 : (5089980204491544276710041 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5089980204491544276710041 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (25907898482115782891928829652023125355054790221681 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3257577527796366783129 : Int) * (3257577527796366783129 : Int) * (25907898482115782891928829652023125355054790221681 : Int) = (10611811349603888801574826337237231719030641 : Int) * 5089980204491544276710041 * 5089980204491544276710041 := by decide +kernel
  have hBridge15 : (q11EdgeS005G033082P05LogP1 * (q11EdgeS005G033082P05LogY ^ 2)) = N3.frac (10611811349603888801574826337237231719030641) (25907898482115782891928829652023125355054790221681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (25907898482115782891928829652023125355054790221681 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (25907898482115782891928829652023125355054790221681 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (10611811349603888801574826337237231719030641 : Int) * 25907898482115782891928829652023125355054790221681 = (10611811349603888801574826337237231719030641 : Int) * 25907898482115782891928829652023125355054790221681 := by decide +kernel
  have hBridge19 : (q11EdgeS005G033082P05LogP1 * (q11EdgeS005G033082P05LogY ^ 2)) = q11EdgeS005G033082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082P05LogY ^ 2) 1 q11EdgeS005G033082P05LogP1 q11EdgeS005G033082P05LogP2 q11EdgeS005G033082P05LogP1_exact hBridge19
theorem q11EdgeS005G033082P05LogP3_exact : (q11EdgeS005G033082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G033082P05LogP3 := by
  have hBridge1 : q11EdgeS005G033082P05LogP3 = N3.frac (34568798181684062579472977398410500754978234275418401343352855689) (131870690413945862176348385901612232022638430786588863353000524951748598921) := by simp only [q11EdgeS005G033082P05LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G033082P05LogP2 = N3.frac (10611811349603888801574826337237231719030641) (25907898482115782891928829652023125355054790221681) := by simp only [q11EdgeS005G033082P05LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G033082P05LogY = N3.frac (57075191877) (2256098447429) := by simp only [q11EdgeS005G033082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2256098447429 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2256098447429 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5089980204491544276710041 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (57075191877 : Int) * (57075191877 : Int) * (5089980204491544276710041 : Int) = (3257577527796366783129 : Int) * 2256098447429 * 2256098447429 := by decide +kernel
  have hBridge8 : (q11EdgeS005G033082P05LogY * q11EdgeS005G033082P05LogY) = N3.frac (3257577527796366783129) (5089980204491544276710041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082P05LogY ^ 2) = (q11EdgeS005G033082P05LogY * q11EdgeS005G033082P05LogY) := pow_two q11EdgeS005G033082P05LogY
  have hBridge10 : (q11EdgeS005G033082P05LogY ^ 2) = N3.frac (3257577527796366783129) (5089980204491544276710041) := hBridge9.trans hBridge8
  have hInt11 : (25907898482115782891928829652023125355054790221681 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5089980204491544276710041 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (131870690413945862176348385901612232022638430786588863353000524951748598921 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (10611811349603888801574826337237231719030641 : Int) * (3257577527796366783129 : Int) * (131870690413945862176348385901612232022638430786588863353000524951748598921 : Int) = (34568798181684062579472977398410500754978234275418401343352855689 : Int) * 25907898482115782891928829652023125355054790221681 * 5089980204491544276710041 := by decide +kernel
  have hBridge15 : (q11EdgeS005G033082P05LogP2 * (q11EdgeS005G033082P05LogY ^ 2)) = N3.frac (34568798181684062579472977398410500754978234275418401343352855689) (131870690413945862176348385901612232022638430786588863353000524951748598921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (131870690413945862176348385901612232022638430786588863353000524951748598921 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (131870690413945862176348385901612232022638430786588863353000524951748598921 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (34568798181684062579472977398410500754978234275418401343352855689 : Int) * 131870690413945862176348385901612232022638430786588863353000524951748598921 = (34568798181684062579472977398410500754978234275418401343352855689 : Int) * 131870690413945862176348385901612232022638430786588863353000524951748598921 := by decide +kernel
  have hBridge19 : (q11EdgeS005G033082P05LogP2 * (q11EdgeS005G033082P05LogY ^ 2)) = q11EdgeS005G033082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082P05LogY ^ 2) 2 q11EdgeS005G033082P05LogP2 q11EdgeS005G033082P05LogP3 q11EdgeS005G033082P05LogP2_exact hBridge19
theorem q11EdgeS005G033082P05LogP4_exact : (q11EdgeS005G033082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G033082P05LogP4 := by
  have hBridge1 : q11EdgeS005G033082P05LogP4 = N3.frac (112610540119581907877536184081063793699189523233800155000700354002098266995204696870881) (671219203759617287144102397265436438276817668649639937061989883386662342281680805611901853122465761) := by simp only [q11EdgeS005G033082P05LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G033082P05LogP3 = N3.frac (34568798181684062579472977398410500754978234275418401343352855689) (131870690413945862176348385901612232022638430786588863353000524951748598921) := by simp only [q11EdgeS005G033082P05LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G033082P05LogY = N3.frac (57075191877) (2256098447429) := by simp only [q11EdgeS005G033082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2256098447429 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2256098447429 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5089980204491544276710041 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (57075191877 : Int) * (57075191877 : Int) * (5089980204491544276710041 : Int) = (3257577527796366783129 : Int) * 2256098447429 * 2256098447429 := by decide +kernel
  have hBridge8 : (q11EdgeS005G033082P05LogY * q11EdgeS005G033082P05LogY) = N3.frac (3257577527796366783129) (5089980204491544276710041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082P05LogY ^ 2) = (q11EdgeS005G033082P05LogY * q11EdgeS005G033082P05LogY) := pow_two q11EdgeS005G033082P05LogY
  have hBridge10 : (q11EdgeS005G033082P05LogY ^ 2) = N3.frac (3257577527796366783129) (5089980204491544276710041) := hBridge9.trans hBridge8
  have hInt11 : (131870690413945862176348385901612232022638430786588863353000524951748598921 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5089980204491544276710041 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (671219203759617287144102397265436438276817668649639937061989883386662342281680805611901853122465761 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (34568798181684062579472977398410500754978234275418401343352855689 : Int) * (3257577527796366783129 : Int) * (671219203759617287144102397265436438276817668649639937061989883386662342281680805611901853122465761 : Int) = (112610540119581907877536184081063793699189523233800155000700354002098266995204696870881 : Int) * 131870690413945862176348385901612232022638430786588863353000524951748598921 * 5089980204491544276710041 := by decide +kernel
  have hBridge15 : (q11EdgeS005G033082P05LogP3 * (q11EdgeS005G033082P05LogY ^ 2)) = N3.frac (112610540119581907877536184081063793699189523233800155000700354002098266995204696870881) (671219203759617287144102397265436438276817668649639937061989883386662342281680805611901853122465761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (671219203759617287144102397265436438276817668649639937061989883386662342281680805611901853122465761 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (671219203759617287144102397265436438276817668649639937061989883386662342281680805611901853122465761 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (112610540119581907877536184081063793699189523233800155000700354002098266995204696870881 : Int) * 671219203759617287144102397265436438276817668649639937061989883386662342281680805611901853122465761 = (112610540119581907877536184081063793699189523233800155000700354002098266995204696870881 : Int) * 671219203759617287144102397265436438276817668649639937061989883386662342281680805611901853122465761 := by decide +kernel
  have hBridge19 : (q11EdgeS005G033082P05LogP3 * (q11EdgeS005G033082P05LogY ^ 2)) = q11EdgeS005G033082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082P05LogY ^ 2) 3 q11EdgeS005G033082P05LogP3 q11EdgeS005G033082P05LogP4 q11EdgeS005G033082P05LogP3_exact hBridge19
theorem q11EdgeS005G033082P05LogP5_exact : (q11EdgeS005G033082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G033082P05LogP5 := by
  have hBridge1 : q11EdgeS005G033082P05LogP5 = N3.frac (366837564886561209319096780348670475606778741352728211451598777258149149067927155094546083607222074242166649) (3416492460011028324205575609533029542964058749677643473964239482075860174746081220294414635017892265431416419518462747406201) := by simp only [q11EdgeS005G033082P05LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G033082P05LogP4 = N3.frac (112610540119581907877536184081063793699189523233800155000700354002098266995204696870881) (671219203759617287144102397265436438276817668649639937061989883386662342281680805611901853122465761) := by simp only [q11EdgeS005G033082P05LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G033082P05LogY = N3.frac (57075191877) (2256098447429) := by simp only [q11EdgeS005G033082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2256098447429 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2256098447429 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5089980204491544276710041 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (57075191877 : Int) * (57075191877 : Int) * (5089980204491544276710041 : Int) = (3257577527796366783129 : Int) * 2256098447429 * 2256098447429 := by decide +kernel
  have hBridge8 : (q11EdgeS005G033082P05LogY * q11EdgeS005G033082P05LogY) = N3.frac (3257577527796366783129) (5089980204491544276710041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082P05LogY ^ 2) = (q11EdgeS005G033082P05LogY * q11EdgeS005G033082P05LogY) := pow_two q11EdgeS005G033082P05LogY
  have hBridge10 : (q11EdgeS005G033082P05LogY ^ 2) = N3.frac (3257577527796366783129) (5089980204491544276710041) := hBridge9.trans hBridge8
  have hInt11 : (671219203759617287144102397265436438276817668649639937061989883386662342281680805611901853122465761 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5089980204491544276710041 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3416492460011028324205575609533029542964058749677643473964239482075860174746081220294414635017892265431416419518462747406201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (112610540119581907877536184081063793699189523233800155000700354002098266995204696870881 : Int) * (3257577527796366783129 : Int) * (3416492460011028324205575609533029542964058749677643473964239482075860174746081220294414635017892265431416419518462747406201 : Int) = (366837564886561209319096780348670475606778741352728211451598777258149149067927155094546083607222074242166649 : Int) * 671219203759617287144102397265436438276817668649639937061989883386662342281680805611901853122465761 * 5089980204491544276710041 := by decide +kernel
  have hBridge15 : (q11EdgeS005G033082P05LogP4 * (q11EdgeS005G033082P05LogY ^ 2)) = N3.frac (366837564886561209319096780348670475606778741352728211451598777258149149067927155094546083607222074242166649) (3416492460011028324205575609533029542964058749677643473964239482075860174746081220294414635017892265431416419518462747406201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3416492460011028324205575609533029542964058749677643473964239482075860174746081220294414635017892265431416419518462747406201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3416492460011028324205575609533029542964058749677643473964239482075860174746081220294414635017892265431416419518462747406201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (366837564886561209319096780348670475606778741352728211451598777258149149067927155094546083607222074242166649 : Int) * 3416492460011028324205575609533029542964058749677643473964239482075860174746081220294414635017892265431416419518462747406201 = (366837564886561209319096780348670475606778741352728211451598777258149149067927155094546083607222074242166649 : Int) * 3416492460011028324205575609533029542964058749677643473964239482075860174746081220294414635017892265431416419518462747406201 := by decide +kernel
  have hBridge19 : (q11EdgeS005G033082P05LogP4 * (q11EdgeS005G033082P05LogY ^ 2)) = q11EdgeS005G033082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082P05LogY ^ 2) 4 q11EdgeS005G033082P05LogP4 q11EdgeS005G033082P05LogP5 q11EdgeS005G033082P05LogP4_exact hBridge19
theorem q11EdgeS005G033082P05LogP6_exact : (q11EdgeS005G033082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G033082P05LogP6 := by
  have hBridge1 : q11EdgeS005G033082P05LogP6 = N3.frac (1195001807726003351267419199670289285099135926343021852360767916678380763346914537552750719435498052404336555187450087791259664721) (17389878990250753107031103471384167558332649335503517645695274101157081711734170370640155355612653621203363657549759250434918822583064756086522364241) := by simp only [q11EdgeS005G033082P05LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G033082P05LogP5 = N3.frac (366837564886561209319096780348670475606778741352728211451598777258149149067927155094546083607222074242166649) (3416492460011028324205575609533029542964058749677643473964239482075860174746081220294414635017892265431416419518462747406201) := by simp only [q11EdgeS005G033082P05LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G033082P05LogY = N3.frac (57075191877) (2256098447429) := by simp only [q11EdgeS005G033082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2256098447429 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2256098447429 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5089980204491544276710041 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (57075191877 : Int) * (57075191877 : Int) * (5089980204491544276710041 : Int) = (3257577527796366783129 : Int) * 2256098447429 * 2256098447429 := by decide +kernel
  have hBridge8 : (q11EdgeS005G033082P05LogY * q11EdgeS005G033082P05LogY) = N3.frac (3257577527796366783129) (5089980204491544276710041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082P05LogY ^ 2) = (q11EdgeS005G033082P05LogY * q11EdgeS005G033082P05LogY) := pow_two q11EdgeS005G033082P05LogY
  have hBridge10 : (q11EdgeS005G033082P05LogY ^ 2) = N3.frac (3257577527796366783129) (5089980204491544276710041) := hBridge9.trans hBridge8
  have hInt11 : (3416492460011028324205575609533029542964058749677643473964239482075860174746081220294414635017892265431416419518462747406201 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5089980204491544276710041 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (17389878990250753107031103471384167558332649335503517645695274101157081711734170370640155355612653621203363657549759250434918822583064756086522364241 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (366837564886561209319096780348670475606778741352728211451598777258149149067927155094546083607222074242166649 : Int) * (3257577527796366783129 : Int) * (17389878990250753107031103471384167558332649335503517645695274101157081711734170370640155355612653621203363657549759250434918822583064756086522364241 : Int) = (1195001807726003351267419199670289285099135926343021852360767916678380763346914537552750719435498052404336555187450087791259664721 : Int) * 3416492460011028324205575609533029542964058749677643473964239482075860174746081220294414635017892265431416419518462747406201 * 5089980204491544276710041 := by decide +kernel
  have hBridge15 : (q11EdgeS005G033082P05LogP5 * (q11EdgeS005G033082P05LogY ^ 2)) = N3.frac (1195001807726003351267419199670289285099135926343021852360767916678380763346914537552750719435498052404336555187450087791259664721) (17389878990250753107031103471384167558332649335503517645695274101157081711734170370640155355612653621203363657549759250434918822583064756086522364241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17389878990250753107031103471384167558332649335503517645695274101157081711734170370640155355612653621203363657549759250434918822583064756086522364241 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (17389878990250753107031103471384167558332649335503517645695274101157081711734170370640155355612653621203363657549759250434918822583064756086522364241 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1195001807726003351267419199670289285099135926343021852360767916678380763346914537552750719435498052404336555187450087791259664721 : Int) * 17389878990250753107031103471384167558332649335503517645695274101157081711734170370640155355612653621203363657549759250434918822583064756086522364241 = (1195001807726003351267419199670289285099135926343021852360767916678380763346914537552750719435498052404336555187450087791259664721 : Int) * 17389878990250753107031103471384167558332649335503517645695274101157081711734170370640155355612653621203363657549759250434918822583064756086522364241 := by decide +kernel
  have hBridge19 : (q11EdgeS005G033082P05LogP5 * (q11EdgeS005G033082P05LogY ^ 2)) = q11EdgeS005G033082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082P05LogY ^ 2) 5 q11EdgeS005G033082P05LogP5 q11EdgeS005G033082P05LogP6 q11EdgeS005G033082P05LogP5_exact hBridge19
def q11EdgeS005G033082P05LogPositive : QI := ⟨((13910791437 : Rat) / 274877906944), ((27821582875 : Rat) / 549755813888)⟩
theorem q11EdgeS005G033082P05LogPositive_exact : logPos q11EdgeS005G033082P05LogArgument q11EdgeS005G033082P05LogK = q11EdgeS005G033082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G033082P05LogArgument q11EdgeS005G033082P05LogK q11EdgeS005G033082P05LogDown q11EdgeS005G033082P05LogUp q11EdgeS005G033082P05LogY q11EdgeS005G033082P05LogH0 q11EdgeS005G033082P05LogP6 q11EdgeS005G033082P05LogPositive
    q11EdgeS005G033082P05LogDown_exact q11EdgeS005G033082P05LogUp_exact q11EdgeS005G033082P05LogY_exact q11EdgeS005G033082P05LogH0_exact q11EdgeS005G033082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G033082P05LogDown = N3.frac (1156586819653) (1099511627776) := by simp only [q11EdgeS005G033082P05LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G033082P05LogUp = N3.frac (578293409827) (549755813888) := by simp only [q11EdgeS005G033082P05LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G033082P05LogY = N3.frac (57075191877) (2256098447429) := by simp only [q11EdgeS005G033082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G033082P05LogH0 = N3.frac (119602755634175718807261904925681372066947794862924448580421888343119623590316100433797122588292685731674122583971817485653892) (119577236100385991347195146333656034003742056238717521588748381872655106116112842710304512225626229290099574683146196159217035) := by simp only [q11EdgeS005G033082P05LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G033082P05LogP6 = N3.frac (1195001807726003351267419199670289285099135926343021852360767916678380763346914537552750719435498052404336555187450087791259664721) (17389878990250753107031103471384167558332649335503517645695274101157081711734170370640155355612653621203363657549759250434918822583064756086522364241) := by simp only [q11EdgeS005G033082P05LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1156586819653 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G033082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2256098447429 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2256098447429 ≤ (57075191877 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G033082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2256098447429 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (119577236100385991347195146333656034003742056238717521588748381872655106116112842710304512225626229290099574683146196159217035 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (269778016713931805466027997737245839925160083856362603854474013778233192498551426639285690452048485248653215283459367767836635551748753015 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (57075191877 : Int) * (119602755634175718807261904925681372066947794862924448580421888343119623590316100433797122588292685731674122583971817485653892 : Int) * (269778016713931805466027997737245839925160083856362603854474013778233192498551426639285690452048485248653215283459367767836635551748753015 : Int) = (6826350226838521969658870804625795735685673481543447816081999542794222129181307071341373707417295911970960682915810527754119580711835284 : Int) * 2256098447429 * 119577236100385991347195146333656034003742056238717521588748381872655106116112842710304512225626229290099574683146196159217035 := by decide +kernel
  have hBridge21 : (q11EdgeS005G033082P05LogY * q11EdgeS005G033082P05LogH0) = N3.frac (6826350226838521969658870804625795735685673481543447816081999542794222129181307071341373707417295911970960682915810527754119580711835284) (269778016713931805466027997737245839925160083856362603854474013778233192498551426639285690452048485248653215283459367767836635551748753015) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (269778016713931805466027997737245839925160083856362603854474013778233192498551426639285690452048485248653215283459367767836635551748753015 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (269778016713931805466027997737245839925160083856362603854474013778233192498551426639285690452048485248653215283459367767836635551748753015 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (6826350226838521969658870804625795735685673481543447816081999542794222129181307071341373707417295911970960682915810527754119580711835284 : Int) * (269778016713931805466027997737245839925160083856362603854474013778233192498551426639285690452048485248653215283459367767836635551748753015 : Int) = (13652700453677043939317741609251591471371346963086895632163999085588444258362614142682747414834591823941921365831621055508239161423670568 : Int) * 1 * 269778016713931805466027997737245839925160083856362603854474013778233192498551426639285690452048485248653215283459367767836635551748753015 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G033082P05LogY * q11EdgeS005G033082P05LogH0)) = N3.frac (13652700453677043939317741609251591471371346963086895632163999085588444258362614142682747414834591823941921365831621055508239161423670568) (269778016713931805466027997737245839925160083856362603854474013778233192498551426639285690452048485248653215283459367767836635551748753015) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2256098447429 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (17389878990250753107031103471384167558332649335503517645695274101157081711734170370640155355612653621203363657549759250434918822583064756086522364241 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (39233278990882910312170870405402472757965879957749774688421213204863085542291951504368627982641067215903663422470494679218951148637301099595371683956006527986389 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (57075191877 : Int) * (1195001807726003351267419199670289285099135926343021852360767916678380763346914537552750719435498052404336555187450087791259664721 : Int) * (39233278990882910312170870405402472757965879957749774688421213204863085542291951504368627982641067215903663422470494679218951148637301099595371683956006527986389 : Int) = (68204957469323502315932981959775536083130339962932111143494794271484130565690875946743969320930844466037310074208913463046640487481762671317 : Int) * 2256098447429 * 17389878990250753107031103471384167558332649335503517645695274101157081711734170370640155355612653621203363657549759250434918822583064756086522364241 := by decide +kernel
  have hBridge31 : (q11EdgeS005G033082P05LogY * q11EdgeS005G033082P05LogP6) = N3.frac (68204957469323502315932981959775536083130339962932111143494794271484130565690875946743969320930844466037310074208913463046640487481762671317) (39233278990882910312170870405402472757965879957749774688421213204863085542291951504368627982641067215903663422470494679218951148637301099595371683956006527986389) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2256098447429 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2256098447429 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (5089980204491544276710041 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (57075191877 : Int) * (57075191877 : Int) * (5089980204491544276710041 : Int) = (3257577527796366783129 : Int) * 2256098447429 * 2256098447429 := by decide +kernel
  have hBridge36 : (q11EdgeS005G033082P05LogY * q11EdgeS005G033082P05LogY) = N3.frac (3257577527796366783129) (5089980204491544276710041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G033082P05LogY ^ 2) = (q11EdgeS005G033082P05LogY * q11EdgeS005G033082P05LogY) := pow_two q11EdgeS005G033082P05LogY
  have hBridge38 : (q11EdgeS005G033082P05LogY ^ 2) = N3.frac (3257577527796366783129) (5089980204491544276710041) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (5089980204491544276710041 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (5089980204491544276710041 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 5089980204491544276710041 - (3257577527796366783129 : Int) * 1) * (5089980204491544276710041 : Int) = (5086722626963747909926912 : Int) * 1 * 5089980204491544276710041 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G033082P05LogY ^ 2)) = N3.frac (5086722626963747909926912) (5089980204491544276710041) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (39233278990882910312170870405402472757965879957749774688421213204863085542291951504368627982641067215903663422470494679218951148637301099595371683956006527986389 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (5089980204491544276710041 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (39208169767890316686781554290124240796986865665990421553439196476365370614976076004420479142236085124548803329809080469447719605438080579762860883831606736846848 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (5086722626963747909926912 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (68204957469323502315932981959775536083130339962932111143494794271484130565690875946743969320930844466037310074208913463046640487481762671317 : Int) * 5089980204491544276710041 * (39208169767890316686781554290124240796986865665990421553439196476365370614976076004420479142236085124548803329809080469447719605438080579762860883831606736846848 : Int) = (68204957469323502315932981959775536083130339962932111143494794271484130565690875946743969320930844466037310074208913463046640487481762671317 : Int) * 39233278990882910312170870405402472757965879957749774688421213204863085542291951504368627982641067215903663422470494679218951148637301099595371683956006527986389 * (5086722626963747909926912 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G033082P05LogY * q11EdgeS005G033082P05LogP6) / ((1 : Rat) - (q11EdgeS005G033082P05LogY ^ 2))) = N3.frac (68204957469323502315932981959775536083130339962932111143494794271484130565690875946743969320930844466037310074208913463046640487481762671317) (39208169767890316686781554290124240796986865665990421553439196476365370614976076004420479142236085124548803329809080469447719605438080579762860883831606736846848) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (39208169767890316686781554290124240796986865665990421553439196476365370614976076004420479142236085124548803329809080469447719605438080579762860883831606736846848 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (19604084883945158343390777145062120398493432832995210776719598238182685307488038002210239571118042562274401664904540234723859802719040289881430441915803368423424 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (68204957469323502315932981959775536083130339962932111143494794271484130565690875946743969320930844466037310074208913463046640487481762671317 : Int) * (19604084883945158343390777145062120398493432832995210776719598238182685307488038002210239571118042562274401664904540234723859802719040289881430441915803368423424 : Int) = (68204957469323502315932981959775536083130339962932111143494794271484130565690875946743969320930844466037310074208913463046640487481762671317 : Int) * 1 * 39208169767890316686781554290124240796986865665990421553439196476365370614976076004420479142236085124548803329809080469447719605438080579762860883831606736846848 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G033082P05LogY * q11EdgeS005G033082P05LogP6) / ((1 : Rat) - (q11EdgeS005G033082P05LogY ^ 2)))) = N3.frac (68204957469323502315932981959775536083130339962932111143494794271484130565690875946743969320930844466037310074208913463046640487481762671317) (19604084883945158343390777145062120398493432832995210776719598238182685307488038002210239571118042562274401664904540234723859802719040289881430441915803368423424) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS005G033082P05LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G033082P05LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS005G033082P05LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G033082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((578293409827 : Int) * 1099511627776 - (1156586819653 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G033082P05LogUp - q11EdgeS005G033082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1156586819653 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1156586819653 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1156586819653 : Int) = (1 : Int) * 1099511627776 * (1156586819653 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G033082P05LogUp - q11EdgeS005G033082P05LogDown) / q11EdgeS005G033082P05LogDown) = N3.frac (1) (1156586819653) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (269778016713931805466027997737245839925160083856362603854474013778233192498551426639285690452048485248653215283459367767836635551748753015 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (19604084883945158343390777145062120398493432832995210776719598238182685307488038002210239571118042562274401664904540234723859802719040289881430441915803368423424 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (686142970938080542018677200077174213947270149154832377185185938336393985762081330077358384989131489679604058271658908215335093095166410145850065467053117894819840 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((13652700453677043939317741609251591471371346963086895632163999085588444258362614142682747414834591823941921365831621055508239161423670568 : Int) * 19604084883945158343390777145062120398493432832995210776719598238182685307488038002210239571118042562274401664904540234723859802719040289881430441915803368423424 - (68204957469323502315932981959775536083130339962932111143494794271484130565690875946743969320930844466037310074208913463046640487481762671317 : Int) * 269778016713931805466027997737245839925160083856362603854474013778233192498551426639285690452048485248653215283459367767836635551748753015) * (686142970938080542018677200077174213947270149154832377185185938336393985762081330077358384989131489679604058271658908215335093095166410145850065467053117894819840 : Int) = (34723750158438622912619417282443184308108677977008595721255158750474445010561217691034507831737748916846123145997527523582726711005292733849917842242328129266913 : Int) * 269778016713931805466027997737245839925160083856362603854474013778233192498551426639285690452048485248653215283459367767836635551748753015 * 19604084883945158343390777145062120398493432832995210776719598238182685307488038002210239571118042562274401664904540234723859802719040289881430441915803368423424 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G033082P05LogY * q11EdgeS005G033082P05LogH0)) - ((2 : Rat) * ((q11EdgeS005G033082P05LogY * q11EdgeS005G033082P05LogP6) / ((1 : Rat) - (q11EdgeS005G033082P05LogY ^ 2))))) = N3.frac (34723750158438622912619417282443184308108677977008595721255158750474445010561217691034507831737748916846123145997527523582726711005292733849917842242328129266913) (686142970938080542018677200077174213947270149154832377185185938336393985762081330077358384989131489679604058271658908215335093095166410145850065467053117894819840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G033082P05LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (686142970938080542018677200077174213947270149154832377185185938336393985762081330077358384989131489679604058271658908215335093095166410145850065467053117894819840 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (686142970938080542018677200077174213947270149154832377185185938336393985762081330077358384989131489679604058271658908215335093095166410145850065467053117894819840 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((34723750158438622912619417282443184308108677977008595721255158750474445010561217691034507831737748916846123145997527523582726711005292733849917842242328129266913 : Int) * 1 + (0 : Int) * 686142970938080542018677200077174213947270149154832377185185938336393985762081330077358384989131489679604058271658908215335093095166410145850065467053117894819840) * (686142970938080542018677200077174213947270149154832377185185938336393985762081330077358384989131489679604058271658908215335093095166410145850065467053117894819840 : Int) = (34723750158438622912619417282443184308108677977008595721255158750474445010561217691034507831737748916846123145997527523582726711005292733849917842242328129266913 : Int) * 686142970938080542018677200077174213947270149154832377185185938336393985762081330077358384989131489679604058271658908215335093095166410145850065467053117894819840 * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G033082P05LogY * q11EdgeS005G033082P05LogH0)) - ((2 : Rat) * ((q11EdgeS005G033082P05LogY * q11EdgeS005G033082P05LogP6) / ((1 : Rat) - (q11EdgeS005G033082P05LogY ^ 2))))) + ((q11EdgeS005G033082P05LogK : Rat) * L2.lo)) = N3.frac (34723750158438622912619417282443184308108677977008595721255158750474445010561217691034507831737748916846123145997527523582726711005292733849917842242328129266913) (686142970938080542018677200077174213947270149154832377185185938336393985762081330077358384989131489679604058271658908215335093095166410145850065467053117894819840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (269778016713931805466027997737245839925160083856362603854474013778233192498551426639285690452048485248653215283459367767836635551748753015 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (19604084883945158343390777145062120398493432832995210776719598238182685307488038002210239571118042562274401664904540234723859802719040289881430441915803368423424 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (686142970938080542018677200077174213947270149154832377185185938336393985762081330077358384989131489679604058271658908215335093095166410145850065467053117894819840 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((13652700453677043939317741609251591471371346963086895632163999085588444258362614142682747414834591823941921365831621055508239161423670568 : Int) * 19604084883945158343390777145062120398493432832995210776719598238182685307488038002210239571118042562274401664904540234723859802719040289881430441915803368423424 + (68204957469323502315932981959775536083130339962932111143494794271484130565690875946743969320930844466037310074208913463046640487481762671317 : Int) * 269778016713931805466027997737245839925160083856362603854474013778233192498551426639285690452048485248653215283459367767836635551748753015) * (686142970938080542018677200077174213947270149154832377185185938336393985762081330077358384989131489679604058271658908215335093095166410145850065467053117894819840 : Int) = (34723750158438622917393764305295829470223986714192883247074282547879692790605853290038396971336110233118200998462686636205338416199916676263182676366051516259103 : Int) * 269778016713931805466027997737245839925160083856362603854474013778233192498551426639285690452048485248653215283459367767836635551748753015 * 19604084883945158343390777145062120398493432832995210776719598238182685307488038002210239571118042562274401664904540234723859802719040289881430441915803368423424 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G033082P05LogY * q11EdgeS005G033082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G033082P05LogY * q11EdgeS005G033082P05LogP6) / ((1 : Rat) - (q11EdgeS005G033082P05LogY ^ 2))))) = N3.frac (34723750158438622917393764305295829470223986714192883247074282547879692790605853290038396971336110233118200998462686636205338416199916676263182676366051516259103) (686142970938080542018677200077174213947270149154832377185185938336393985762081330077358384989131489679604058271658908215335093095166410145850065467053117894819840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (686142970938080542018677200077174213947270149154832377185185938336393985762081330077358384989131489679604058271658908215335093095166410145850065467053117894819840 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1156586819653 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (686142970938080542018677200077174213947270149154832377185185938336393985762081330077358384989131489679604058271658908215335093095166410145850065467053117894819840 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((34723750158438622917393764305295829470223986714192883247074282547879692790605853290038396971336110233118200998462686636205338416199916676263182676366051516259103 : Int) * 1156586819653 + (1 : Int) * 686142970938080542018677200077174213947270149154832377185185938336393985762081330077358384989131489679604058271658908215335093095166410145850065467053117894819840) * (686142970938080542018677200077174213947270149154832377185185938336393985762081330077358384989131489679604058271658908215335093095166410145850065467053117894819840 : Int) = (34723750159031871049984396493225851506346525150591277434710862359756745940025048148761187834588526350515872781041530277901443557605456449890283762987853191748383 : Int) * 686142970938080542018677200077174213947270149154832377185185938336393985762081330077358384989131489679604058271658908215335093095166410145850065467053117894819840 * 1156586819653 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G033082P05LogY * q11EdgeS005G033082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G033082P05LogY * q11EdgeS005G033082P05LogP6) / ((1 : Rat) - (q11EdgeS005G033082P05LogY ^ 2))))) + ((q11EdgeS005G033082P05LogUp - q11EdgeS005G033082P05LogDown) / q11EdgeS005G033082P05LogDown)) = N3.frac (34723750159031871049984396493225851506346525150591277434710862359756745940025048148761187834588526350515872781041530277901443557605456449890283762987853191748383) (686142970938080542018677200077174213947270149154832377185185938336393985762081330077358384989131489679604058271658908215335093095166410145850065467053117894819840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G033082P05LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (686142970938080542018677200077174213947270149154832377185185938336393985762081330077358384989131489679604058271658908215335093095166410145850065467053117894819840 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (686142970938080542018677200077174213947270149154832377185185938336393985762081330077358384989131489679604058271658908215335093095166410145850065467053117894819840 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((34723750159031871049984396493225851506346525150591277434710862359756745940025048148761187834588526350515872781041530277901443557605456449890283762987853191748383 : Int) * 1 + (0 : Int) * 686142970938080542018677200077174213947270149154832377185185938336393985762081330077358384989131489679604058271658908215335093095166410145850065467053117894819840) * (686142970938080542018677200077174213947270149154832377185185938336393985762081330077358384989131489679604058271658908215335093095166410145850065467053117894819840 : Int) = (34723750159031871049984396493225851506346525150591277434710862359756745940025048148761187834588526350515872781041530277901443557605456449890283762987853191748383 : Int) * 686142970938080542018677200077174213947270149154832377185185938336393985762081330077358384989131489679604058271658908215335093095166410145850065467053117894819840 * 1 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G033082P05LogY * q11EdgeS005G033082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G033082P05LogY * q11EdgeS005G033082P05LogP6) / ((1 : Rat) - (q11EdgeS005G033082P05LogY ^ 2))))) + ((q11EdgeS005G033082P05LogUp - q11EdgeS005G033082P05LogDown) / q11EdgeS005G033082P05LogDown)) + ((q11EdgeS005G033082P05LogK : Rat) * L2.hi)) = N3.frac (34723750159031871049984396493225851506346525150591277434710862359756745940025048148761187834588526350515872781041530277901443557605456449890283762987853191748383) (686142970938080542018677200077174213947270149154832377185185938336393985762081330077358384989131489679604058271658908215335093095166410145850065467053117894819840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (686142970938080542018677200077174213947270149154832377185185938336393985762081330077358384989131489679604058271658908215335093095166410145850065467053117894819840 : Nat) := by decide +kernel
  have hInt113 : (55643165748 : Int) * 686142970938080542018677200077174213947270149154832377185185938336393985762081330077358384989131489679604058271658908215335093095166410145850065467053117894819840 ≤ (34723750158438622912619417282443184308108677977008595721255158750474445010561217691034507831737748916846123145997527523582726711005292733849917842242328129266913 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (34723750158438622912619417282443184308108677977008595721255158750474445010561217691034507831737748916846123145997527523582726711005292733849917842242328129266913 : Int) * 1099511627776 < ((55643165748 : Int)+1) * 686142970938080542018677200077174213947270149154832377185185938336393985762081330077358384989131489679604058271658908215335093095166410145850065467053117894819840 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G033082P05LogY * q11EdgeS005G033082P05LogH0)) - ((2 : Rat) * ((q11EdgeS005G033082P05LogY * q11EdgeS005G033082P05LogP6) / ((1 : Rat) - (q11EdgeS005G033082P05LogY ^ 2))))) + ((q11EdgeS005G033082P05LogK : Rat) * L2.lo))) = N3.frac (55643165748) 1099511627776 := root129_rdn_cert (55643165748 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (686142970938080542018677200077174213947270149154832377185185938336393985762081330077358384989131489679604058271658908215335093095166410145850065467053117894819840 : Nat) := by decide +kernel
  have hInt117 : ((55643165750 : Int)-1) * 686142970938080542018677200077174213947270149154832377185185938336393985762081330077358384989131489679604058271658908215335093095166410145850065467053117894819840 < (34723750159031871049984396493225851506346525150591277434710862359756745940025048148761187834588526350515872781041530277901443557605456449890283762987853191748383 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (34723750159031871049984396493225851506346525150591277434710862359756745940025048148761187834588526350515872781041530277901443557605456449890283762987853191748383 : Int) * 1099511627776 ≤ (55643165750 : Int) * 686142970938080542018677200077174213947270149154832377185185938336393985762081330077358384989131489679604058271658908215335093095166410145850065467053117894819840 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G033082P05LogY * q11EdgeS005G033082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G033082P05LogY * q11EdgeS005G033082P05LogP6) / ((1 : Rat) - (q11EdgeS005G033082P05LogY ^ 2))))) + ((q11EdgeS005G033082P05LogUp - q11EdgeS005G033082P05LogDown) / q11EdgeS005G033082P05LogDown)) + ((q11EdgeS005G033082P05LogK : Rat) * L2.hi))) = N3.frac (55643165750) 1099511627776 := root129_rup_cert (55643165750 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G033082P05LogPositive.lo = N3.frac (13910791437) (274877906944) := by simp only [q11EdgeS005G033082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G033082P05LogPositive.hi = N3.frac (27821582875) (549755813888) := by simp only [q11EdgeS005G033082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (55643165748 : Int) * 274877906944 = (13910791437 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G033082P05LogY * q11EdgeS005G033082P05LogH0)) - ((2 : Rat) * ((q11EdgeS005G033082P05LogY * q11EdgeS005G033082P05LogP6) / ((1 : Rat) - (q11EdgeS005G033082P05LogY ^ 2))))) + ((q11EdgeS005G033082P05LogK : Rat) * L2.lo))) = q11EdgeS005G033082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (55643165750 : Int) * 549755813888 = (27821582875 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G033082P05LogY * q11EdgeS005G033082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G033082P05LogY * q11EdgeS005G033082P05LogP6) / ((1 : Rat) - (q11EdgeS005G033082P05LogY ^ 2))))) + ((q11EdgeS005G033082P05LogUp - q11EdgeS005G033082P05LogDown) / q11EdgeS005G033082P05LogDown)) + ((q11EdgeS005G033082P05LogK : Rat) * L2.hi))) = q11EdgeS005G033082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G033082P05LogValue : QI := ⟨((13910791437 : Rat) / 274877906944), ((27821582875 : Rat) / 549755813888)⟩
theorem q11EdgeS005G033082P05LogValue_exact : logI q11EdgeS005G033082P05LogArgument = q11EdgeS005G033082P05LogValue := by
  refine q11LogI082_exact q11EdgeS005G033082P05LogArgument q11EdgeS005G033082P05LogK q11EdgeS005G033082P05LogPositive q11EdgeS005G033082P05LogValue q11EdgeS005G033082P05LogK_exact q11EdgeS005G033082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G033082P05LogArgument = N3.frac (10323346391939395893314393463765281670098244089) (9813910380627622814375953086935409565506250000) := by simp only [q11EdgeS005G033082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (9813910380627622814375953086935409565506250000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 9813910380627622814375953086935409565506250000 < (10323346391939395893314393463765281670098244089 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G033082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G033082P05LogPositive.lo = N3.frac (13910791437) (274877906944) := by simp only [q11EdgeS005G033082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G033082P05LogPositive.hi = N3.frac (27821582875) (549755813888) := by simp only [q11EdgeS005G033082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G033082P05LogValue.lo = N3.frac (13910791437) (274877906944) := by simp only [q11EdgeS005G033082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G033082P05LogValue.hi = N3.frac (27821582875) (549755813888) := by simp only [q11EdgeS005G033082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (13910791437 : Int) * 274877906944 = (13910791437 : Int) * 274877906944 := by decide +kernel
  have hBridge16 : q11EdgeS005G033082P05LogPositive.lo = q11EdgeS005G033082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (27821582875 : Int) * 549755813888 = (27821582875 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G033082P05LogPositive.hi = q11EdgeS005G033082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G033082P05AtanMagnitude : Rat := ((95170125082800682654283 : Rat) / 35580804988975000000000)
def q11EdgeS005G033082P05AtanReduced : Rat := ((35580804988975000000000 : Rat) / 95170125082800682654283)
def q11EdgeS005G033082P05AtanRatio : Rat := ((47153094873099317345717 : Rat) / 416261305320177730617132)
def q11EdgeS005G033082P05AtanDown : Rat := ((124550073321 : Rat) / 1099511627776)
def q11EdgeS005G033082P05AtanUp : Rat := ((62275036661 : Rat) / 549755813888)
def q11EdgeS005G033082P05AtanIndex : Nat := 1
theorem q11EdgeS005G033082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G033082P05AtanArgument = q11EdgeS005G033082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS005G033082P05AtanArgument = N3.frac (-95170125082800682654283) (35580804988975000000000) := by simp only [q11EdgeS005G033082P05AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (35580804988975000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-95170125082800682654283 : Int) * 1 < (0 : Int) * 35580804988975000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G033082P05AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G033082P05AtanArgument) = N3.frac (95170125082800682654283) (35580804988975000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-95170125082800682654283) (35580804988975000000000))
  have hBridge8 : q11EdgeS005G033082P05AtanMagnitude = N3.frac (95170125082800682654283) (35580804988975000000000) := by simp only [q11EdgeS005G033082P05AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (35580804988975000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (35580804988975000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (95170125082800682654283 : Int) * 35580804988975000000000 = (95170125082800682654283 : Int) * 35580804988975000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G033082P05AtanArgument) = q11EdgeS005G033082P05AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G033082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS005G033082P05AtanMagnitude = q11EdgeS005G033082P05AtanReduced := by
  have hBridge1 : q11EdgeS005G033082P05AtanMagnitude = N3.frac (95170125082800682654283) (35580804988975000000000) := by simp only [q11EdgeS005G033082P05AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (35580804988975000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 35580804988975000000000 < (95170125082800682654283 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G033082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (35580804988975000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (95170125082800682654283 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (95170125082800682654283 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 35580804988975000000000 * (95170125082800682654283 : Int) = (35580804988975000000000 : Int) * 1 * (95170125082800682654283 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G033082P05AtanMagnitude) = N3.frac (35580804988975000000000) (95170125082800682654283) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G033082P05AtanReduced = N3.frac (35580804988975000000000) (95170125082800682654283) := by simp only [q11EdgeS005G033082P05AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (95170125082800682654283 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (95170125082800682654283 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (35580804988975000000000 : Int) * 95170125082800682654283 = (35580804988975000000000 : Int) * 95170125082800682654283 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G033082P05AtanMagnitude) = q11EdgeS005G033082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G033082P05AtanIndex_exact : atIdx q11EdgeS005G033082P05AtanReduced = q11EdgeS005G033082P05AtanIndex := by
  have hBridge1 : q11EdgeS005G033082P05AtanReduced = N3.frac (35580804988975000000000) (95170125082800682654283) := by simp only [q11EdgeS005G033082P05AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (95170125082800682654283 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 95170125082800682654283 ≤ (35580804988975000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G033082P05AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (95170125082800682654283 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (35580804988975000000000 : Int) * 8 < (3 : Int) * 95170125082800682654283 := by decide +kernel
  have hBridge25 : q11EdgeS005G033082P05AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G033082P05AtanIndex]
theorem q11EdgeS005G033082P05AtanRatio_exact : (q11EdgeS005G033082P05AtanReduced - (q11EdgeS005G033082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS005G033082P05AtanReduced * ((q11EdgeS005G033082P05AtanIndex : Rat) / 4)) = q11EdgeS005G033082P05AtanRatio := by
  have hBridge1 : q11EdgeS005G033082P05AtanReduced = N3.frac (35580804988975000000000) (95170125082800682654283) := by simp only [q11EdgeS005G033082P05AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G033082P05AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G033082P05AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G033082P05AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G033082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (95170125082800682654283 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (380680500331202730617132 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((35580804988975000000000 : Int) * 4 - (1 : Int) * 95170125082800682654283) * (380680500331202730617132 : Int) = (47153094873099317345717 : Int) * 95170125082800682654283 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G033082P05AtanReduced - ((q11EdgeS005G033082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (47153094873099317345717) (380680500331202730617132) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (95170125082800682654283 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (95170125082800682654283 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (35580804988975000000000 : Int) * (1 : Int) * (95170125082800682654283 : Int) = (8895201247243750000000 : Int) * 95170125082800682654283 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G033082P05AtanReduced * ((q11EdgeS005G033082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (8895201247243750000000) (95170125082800682654283) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (95170125082800682654283 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (95170125082800682654283 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 95170125082800682654283 + (8895201247243750000000 : Int) * 1) * (95170125082800682654283 : Int) = (104065326330044432654283 : Int) * 1 * 95170125082800682654283 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G033082P05AtanReduced * ((q11EdgeS005G033082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (104065326330044432654283) (95170125082800682654283) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (380680500331202730617132 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (95170125082800682654283 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (416261305320177730617132 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (104065326330044432654283 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (47153094873099317345717 : Int) * 95170125082800682654283 * (416261305320177730617132 : Int) = (47153094873099317345717 : Int) * 380680500331202730617132 * (104065326330044432654283 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G033082P05AtanReduced - ((q11EdgeS005G033082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G033082P05AtanReduced * ((q11EdgeS005G033082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (47153094873099317345717) (416261305320177730617132) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G033082P05AtanRatio = N3.frac (47153094873099317345717) (416261305320177730617132) := by simp only [q11EdgeS005G033082P05AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (416261305320177730617132 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (416261305320177730617132 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (47153094873099317345717 : Int) * 416261305320177730617132 = (47153094873099317345717 : Int) * 416261305320177730617132 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G033082P05AtanReduced - ((q11EdgeS005G033082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G033082P05AtanReduced * ((q11EdgeS005G033082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G033082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G033082P05AtanDown_exact : rdn q11EdgeS005G033082P05AtanRatio = q11EdgeS005G033082P05AtanDown := by
  have hBridge1 : q11EdgeS005G033082P05AtanRatio = N3.frac (47153094873099317345717) (416261305320177730617132) := by simp only [q11EdgeS005G033082P05AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (416261305320177730617132 : Nat) := by decide +kernel
  have hInt3 : (124550073321 : Int) * 416261305320177730617132 ≤ (47153094873099317345717 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (47153094873099317345717 : Int) * 1099511627776 < ((124550073321 : Int)+1) * 416261305320177730617132 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G033082P05AtanRatio) = N3.frac (124550073321) 1099511627776 := root129_rdn_cert (124550073321 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G033082P05AtanDown = N3.frac (124550073321) (1099511627776) := by simp only [q11EdgeS005G033082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (124550073321 : Int) * 1099511627776 = (124550073321 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G033082P05AtanRatio) = q11EdgeS005G033082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G033082P05AtanUp_exact : rup q11EdgeS005G033082P05AtanRatio = q11EdgeS005G033082P05AtanUp := by
  have hBridge1 : q11EdgeS005G033082P05AtanRatio = N3.frac (47153094873099317345717) (416261305320177730617132) := by simp only [q11EdgeS005G033082P05AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (416261305320177730617132 : Nat) := by decide +kernel
  have hInt3 : ((124550073322 : Int)-1) * 416261305320177730617132 < (47153094873099317345717 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (47153094873099317345717 : Int) * 1099511627776 ≤ (124550073322 : Int) * 416261305320177730617132 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G033082P05AtanRatio) = N3.frac (124550073322) 1099511627776 := root129_rup_cert (124550073322 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G033082P05AtanUp = N3.frac (62275036661) (549755813888) := by simp only [q11EdgeS005G033082P05AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (124550073322 : Int) * 549755813888 = (62275036661 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G033082P05AtanRatio) = q11EdgeS005G033082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G033082P05AtanH0 : Rat := ((989946323764441524180751975923405846315124831387871422674017643134413857301744817880999340138750261426229160645032168304877 : Rat) / (385 * 2 ^ 400))
def q11EdgeS005G033082P05AtanH1 : Rat := ((816081078840553963447250158671283656357899309430999852564799058170470305897765978178832107275090089 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS005G033082P05AtanH2 : Rat := ((134812585626466518568648422797006931240140116863246979117709564176573478477 : Rat) / (385 * 2 ^ 240))
def q11EdgeS005G033082P05AtanH3 : Rat := ((15917753954716467617521389641045393786609007047655 : Rat) / (77 * 2 ^ 160))
def q11EdgeS005G033082P05AtanH4 : Rat := ((13158569528882522638046567 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G033082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G033082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G033082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G033082P05AtanP1 : Rat := ((15512720764266475969041 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G033082P05AtanP2 : Rat := ((240644505510104278292169693176724339990459681 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G033082P05AtanP3 : Rat := ((3733051017433233027468372559528946649985878719518605176189514735921 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G033082P05AtanP4 : Rat := ((57909778032202608356209217113004717505063870636106976281742584198359452842762097686621761 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G033082P05AtanP5 : Rat := ((898338216134212027520407034802461070910282473663312929843398571585326737009967789254171329063013842104112901201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G033082P05AtanP6 : Rat := ((13935669898759296276765285093458266318013354536184653769951834163910082953678889749195697375486993264391395152387723289323206367718241 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G033082P05AtanH6_exact : hsum (-q11EdgeS005G033082P05AtanDown ^ 2) 6 0 = q11EdgeS005G033082P05AtanH6 := by
  have hBridge1 : q11EdgeS005G033082P05AtanDown = N3.frac (124550073321) (1099511627776) := by simp only [q11EdgeS005G033082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (124550073321 : Int) * (124550073321 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15512720764266475969041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G033082P05AtanDown * q11EdgeS005G033082P05AtanDown) = N3.frac (15512720764266475969041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P05AtanDown ^ 2) = (q11EdgeS005G033082P05AtanDown * q11EdgeS005G033082P05AtanDown) := pow_two q11EdgeS005G033082P05AtanDown
  have hBridge8 : (q11EdgeS005G033082P05AtanDown ^ 2) = N3.frac (15512720764266475969041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G033082P05AtanDown ^ 2)) = N3.frac (-15512720764266475969041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15512720764266475969041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G033082P05AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G033082P05AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G033082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G033082P05AtanH5_exact : hsum (-q11EdgeS005G033082P05AtanDown ^ 2) 5 1 = q11EdgeS005G033082P05AtanH5 := by
  have hBridge1 : q11EdgeS005G033082P05AtanDown = N3.frac (124550073321) (1099511627776) := by simp only [q11EdgeS005G033082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (124550073321 : Int) * (124550073321 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15512720764266475969041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G033082P05AtanDown * q11EdgeS005G033082P05AtanDown) = N3.frac (15512720764266475969041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P05AtanDown ^ 2) = (q11EdgeS005G033082P05AtanDown * q11EdgeS005G033082P05AtanDown) := pow_two q11EdgeS005G033082P05AtanDown
  have hBridge8 : (q11EdgeS005G033082P05AtanDown ^ 2) = N3.frac (15512720764266475969041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G033082P05AtanDown ^ 2)) = N3.frac (-15512720764266475969041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15512720764266475969041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G033082P05AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G033082P05AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G033082P05AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G033082P05AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-15512720764266475969041 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G033082P05AtanDown ^ 2)) * q11EdgeS005G033082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G033082P05AtanDown ^ 2)) * q11EdgeS005G033082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G033082P05AtanDown ^ 2)) * q11EdgeS005G033082P05AtanH6)) = q11EdgeS005G033082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G033082P05AtanDown ^ 2) 5 0 q11EdgeS005G033082P05AtanH6 q11EdgeS005G033082P05AtanH5 q11EdgeS005G033082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f54f06c1d17d19a2 : q11EdgeS005G033082P05AtanH4 = N3.frac (13158569528882522638046567) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G033082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082P05AtanH4_exact : hsum (-q11EdgeS005G033082P05AtanDown ^ 2) 4 2 = q11EdgeS005G033082P05AtanH4 := by
  have hBridge1 : q11EdgeS005G033082P05AtanDown = N3.frac (124550073321) (1099511627776) := by simp only [q11EdgeS005G033082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (124550073321 : Int) * (124550073321 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15512720764266475969041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G033082P05AtanDown * q11EdgeS005G033082P05AtanDown) = N3.frac (15512720764266475969041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P05AtanDown ^ 2) = (q11EdgeS005G033082P05AtanDown * q11EdgeS005G033082P05AtanDown) := pow_two q11EdgeS005G033082P05AtanDown
  have hBridge8 : (q11EdgeS005G033082P05AtanDown ^ 2) = N3.frac (15512720764266475969041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G033082P05AtanDown ^ 2)) = N3.frac (-15512720764266475969041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15512720764266475969041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G033082P05AtanH4 = N3.frac (13158569528882522638046567) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f54f06c1d17d19a2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G033082P05AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G033082P05AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-15512720764266475969041 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-15512720764266475969041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G033082P05AtanDown ^ 2)) * q11EdgeS005G033082P05AtanH5) = N3.frac (-15512720764266475969041) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-15512720764266475969041 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13158569528882522638046567 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G033082P05AtanDown ^ 2)) * q11EdgeS005G033082P05AtanH5)) = N3.frac (13158569528882522638046567) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13158569528882522638046567 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13158569528882522638046567 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G033082P05AtanDown ^ 2)) * q11EdgeS005G033082P05AtanH5)) = q11EdgeS005G033082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G033082P05AtanDown ^ 2) 4 1 q11EdgeS005G033082P05AtanH5 q11EdgeS005G033082P05AtanH4 q11EdgeS005G033082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_13593d58462f1d2c : q11EdgeS005G033082P05AtanH3 = N3.frac (15917753954716467617521389641045393786609007047655) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G033082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082P05AtanH3_exact : hsum (-q11EdgeS005G033082P05AtanDown ^ 2) 3 3 = q11EdgeS005G033082P05AtanH3 := by
  have hBridge1 : q11EdgeS005G033082P05AtanDown = N3.frac (124550073321) (1099511627776) := by simp only [q11EdgeS005G033082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (124550073321 : Int) * (124550073321 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15512720764266475969041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G033082P05AtanDown * q11EdgeS005G033082P05AtanDown) = N3.frac (15512720764266475969041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P05AtanDown ^ 2) = (q11EdgeS005G033082P05AtanDown * q11EdgeS005G033082P05AtanDown) := pow_two q11EdgeS005G033082P05AtanDown
  have hBridge8 : (q11EdgeS005G033082P05AtanDown ^ 2) = N3.frac (15512720764266475969041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G033082P05AtanDown ^ 2)) = N3.frac (-15512720764266475969041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15512720764266475969041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G033082P05AtanH3 = N3.frac (15917753954716467617521389641045393786609007047655) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_13593d58462f1d2c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G033082P05AtanH4 = N3.frac (13158569528882522638046567) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f54f06c1d17d19a2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-15512720764266475969041 : Int) * (13158569528882522638046567 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-22680579417637783245591931261959918515178703583 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G033082P05AtanDown ^ 2)) * q11EdgeS005G033082P05AtanH4) = N3.frac (-22680579417637783245591931261959918515178703583) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-22680579417637783245591931261959918515178703583 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15917753954716467617521389641045393786609007047655 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G033082P05AtanDown ^ 2)) * q11EdgeS005G033082P05AtanH4)) = N3.frac (15917753954716467617521389641045393786609007047655) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15917753954716467617521389641045393786609007047655 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15917753954716467617521389641045393786609007047655 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G033082P05AtanDown ^ 2)) * q11EdgeS005G033082P05AtanH4)) = q11EdgeS005G033082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G033082P05AtanDown ^ 2) 3 2 q11EdgeS005G033082P05AtanH4 q11EdgeS005G033082P05AtanH3 q11EdgeS005G033082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_01ccf52316e04265 : q11EdgeS005G033082P05AtanH2 = N3.frac (134812585626466518568648422797006931240140116863246979117709564176573478477) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G033082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082P05AtanH2_exact : hsum (-q11EdgeS005G033082P05AtanDown ^ 2) 2 4 = q11EdgeS005G033082P05AtanH2 := by
  have hBridge1 : q11EdgeS005G033082P05AtanDown = N3.frac (124550073321) (1099511627776) := by simp only [q11EdgeS005G033082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (124550073321 : Int) * (124550073321 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15512720764266475969041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G033082P05AtanDown * q11EdgeS005G033082P05AtanDown) = N3.frac (15512720764266475969041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P05AtanDown ^ 2) = (q11EdgeS005G033082P05AtanDown * q11EdgeS005G033082P05AtanDown) := pow_two q11EdgeS005G033082P05AtanDown
  have hBridge8 : (q11EdgeS005G033082P05AtanDown ^ 2) = N3.frac (15512720764266475969041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G033082P05AtanDown ^ 2)) = N3.frac (-15512720764266475969041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15512720764266475969041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G033082P05AtanH2 = N3.frac (134812585626466518568648422797006931240140116863246979117709564176573478477) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_01ccf52316e04265
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G033082P05AtanH3 = N3.frac (15917753954716467617521389641045393786609007047655) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_13593d58462f1d2c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-15512720764266475969041 : Int) * (15917753954716467617521389641045393786609007047655 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-246927672293814961853096952039558895715228639235136131530822664591648855 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G033082P05AtanDown ^ 2)) * q11EdgeS005G033082P05AtanH3) = N3.frac (-246927672293814961853096952039558895715228639235136131530822664591648855) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-246927672293814961853096952039558895715228639235136131530822664591648855 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (134812585626466518568648422797006931240140116863246979117709564176573478477 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G033082P05AtanDown ^ 2)) * q11EdgeS005G033082P05AtanH3)) = N3.frac (134812585626466518568648422797006931240140116863246979117709564176573478477) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (134812585626466518568648422797006931240140116863246979117709564176573478477 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (134812585626466518568648422797006931240140116863246979117709564176573478477 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G033082P05AtanDown ^ 2)) * q11EdgeS005G033082P05AtanH3)) = q11EdgeS005G033082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G033082P05AtanDown ^ 2) 2 3 q11EdgeS005G033082P05AtanH3 q11EdgeS005G033082P05AtanH2 q11EdgeS005G033082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_fb40304ef65d13a8 : q11EdgeS005G033082P05AtanH1 = N3.frac (816081078840553963447250158671283656357899309430999852564799058170470305897765978178832107275090089) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G033082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082P05AtanH1_exact : hsum (-q11EdgeS005G033082P05AtanDown ^ 2) 1 5 = q11EdgeS005G033082P05AtanH1 := by
  have hBridge1 : q11EdgeS005G033082P05AtanDown = N3.frac (124550073321) (1099511627776) := by simp only [q11EdgeS005G033082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (124550073321 : Int) * (124550073321 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15512720764266475969041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G033082P05AtanDown * q11EdgeS005G033082P05AtanDown) = N3.frac (15512720764266475969041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P05AtanDown ^ 2) = (q11EdgeS005G033082P05AtanDown * q11EdgeS005G033082P05AtanDown) := pow_two q11EdgeS005G033082P05AtanDown
  have hBridge8 : (q11EdgeS005G033082P05AtanDown ^ 2) = N3.frac (15512720764266475969041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G033082P05AtanDown ^ 2)) = N3.frac (-15512720764266475969041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15512720764266475969041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G033082P05AtanH1 = N3.frac (816081078840553963447250158671283656357899309430999852564799058170470305897765978178832107275090089) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fb40304ef65d13a8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G033082P05AtanH2 = N3.frac (134812585626466518568648422797006931240140116863246979117709564176573478477) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_01ccf52316e04265
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-15512720764266475969041 : Int) * (134812585626466518568648422797006931240140116863246979117709564176573478477 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-2091309996332139424944399401331302588047310558770487954937320280361429509260211193336098731830557 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G033082P05AtanDown ^ 2)) * q11EdgeS005G033082P05AtanH2) = N3.frac (-2091309996332139424944399401331302588047310558770487954937320280361429509260211193336098731830557) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-2091309996332139424944399401331302588047310558770487954937320280361429509260211193336098731830557 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (816081078840553963447250158671283656357899309430999852564799058170470305897765978178832107275090089 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G033082P05AtanDown ^ 2)) * q11EdgeS005G033082P05AtanH2)) = N3.frac (816081078840553963447250158671283656357899309430999852564799058170470305897765978178832107275090089) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (816081078840553963447250158671283656357899309430999852564799058170470305897765978178832107275090089 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (816081078840553963447250158671283656357899309430999852564799058170470305897765978178832107275090089 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G033082P05AtanDown ^ 2)) * q11EdgeS005G033082P05AtanH2)) = q11EdgeS005G033082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G033082P05AtanDown ^ 2) 1 4 q11EdgeS005G033082P05AtanH2 q11EdgeS005G033082P05AtanH1 q11EdgeS005G033082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_8a05b3cf5497b896 : q11EdgeS005G033082P05AtanH0 = N3.frac (989946323764441524180751975923405846315124831387871422674017643134413857301744817880999340138750261426229160645032168304877) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G033082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082P05AtanH0_exact : hsum (-q11EdgeS005G033082P05AtanDown ^ 2) 0 6 = q11EdgeS005G033082P05AtanH0 := by
  have hBridge1 : q11EdgeS005G033082P05AtanDown = N3.frac (124550073321) (1099511627776) := by simp only [q11EdgeS005G033082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (124550073321 : Int) * (124550073321 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15512720764266475969041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G033082P05AtanDown * q11EdgeS005G033082P05AtanDown) = N3.frac (15512720764266475969041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P05AtanDown ^ 2) = (q11EdgeS005G033082P05AtanDown * q11EdgeS005G033082P05AtanDown) := pow_two q11EdgeS005G033082P05AtanDown
  have hBridge8 : (q11EdgeS005G033082P05AtanDown ^ 2) = N3.frac (15512720764266475969041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G033082P05AtanDown ^ 2)) = N3.frac (-15512720764266475969041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15512720764266475969041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G033082P05AtanH0 = N3.frac (989946323764441524180751975923405846315124831387871422674017643134413857301744817880999340138750261426229160645032168304877) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8a05b3cf5497b896
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G033082P05AtanH1 = N3.frac (816081078840553963447250158671283656357899309430999852564799058170470305897765978178832107275090089) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fb40304ef65d13a8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-15512720764266475969041 : Int) * (816081078840553963447250158671283656357899309430999852564799058170470305897765978178832107275090089 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-4219879299018282836776905297753725301811898851379629765786209133735477174739042051414120874102803676593560564475616644883 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G033082P05AtanDown ^ 2)) * q11EdgeS005G033082P05AtanH1) = N3.frac (-4219879299018282836776905297753725301811898851379629765786209133735477174739042051414120874102803676593560564475616644883) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-4219879299018282836776905297753725301811898851379629765786209133735477174739042051414120874102803676593560564475616644883 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (989946323764441524180751975923405846315124831387871422674017643134413857301744817880999340138750261426229160645032168304877 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G033082P05AtanDown ^ 2)) * q11EdgeS005G033082P05AtanH1)) = N3.frac (989946323764441524180751975923405846315124831387871422674017643134413857301744817880999340138750261426229160645032168304877) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (989946323764441524180751975923405846315124831387871422674017643134413857301744817880999340138750261426229160645032168304877 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (989946323764441524180751975923405846315124831387871422674017643134413857301744817880999340138750261426229160645032168304877 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G033082P05AtanDown ^ 2)) * q11EdgeS005G033082P05AtanH1)) = q11EdgeS005G033082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G033082P05AtanDown ^ 2) 0 5 q11EdgeS005G033082P05AtanH1 q11EdgeS005G033082P05AtanH0 q11EdgeS005G033082P05AtanH1_exact hBridge33
theorem q11EdgeS005G033082P05AtanP0_exact : (q11EdgeS005G033082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G033082P05AtanP0 := by
  have hBridge1 : q11EdgeS005G033082P05AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G033082P05AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G033082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_56d9b930630d5b88 : q11EdgeS005G033082P05AtanP1 = N3.frac (15512720764266475969041) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G033082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082P05AtanP1_exact : (q11EdgeS005G033082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G033082P05AtanP1 := by
  have hBridge1 : q11EdgeS005G033082P05AtanP1 = N3.frac (15512720764266475969041) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_56d9b930630d5b88
  have hBridge2 : q11EdgeS005G033082P05AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G033082P05AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G033082P05AtanDown = N3.frac (124550073321) (1099511627776) := by simp only [q11EdgeS005G033082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (124550073321 : Int) * (124550073321 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15512720764266475969041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G033082P05AtanDown * q11EdgeS005G033082P05AtanDown) = N3.frac (15512720764266475969041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082P05AtanDown ^ 2) = (q11EdgeS005G033082P05AtanDown * q11EdgeS005G033082P05AtanDown) := pow_two q11EdgeS005G033082P05AtanDown
  have hBridge10 : (q11EdgeS005G033082P05AtanDown ^ 2) = N3.frac (15512720764266475969041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (15512720764266475969041 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15512720764266475969041 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G033082P05AtanP0 * (q11EdgeS005G033082P05AtanDown ^ 2)) = N3.frac (15512720764266475969041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15512720764266475969041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (15512720764266475969041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G033082P05AtanP0 * (q11EdgeS005G033082P05AtanDown ^ 2)) = q11EdgeS005G033082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082P05AtanDown ^ 2) 0 q11EdgeS005G033082P05AtanP0 q11EdgeS005G033082P05AtanP1 q11EdgeS005G033082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_5b54ba5a325301cf : q11EdgeS005G033082P05AtanP2 = N3.frac (240644505510104278292169693176724339990459681) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G033082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082P05AtanP2_exact : (q11EdgeS005G033082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G033082P05AtanP2 := by
  have hBridge1 : q11EdgeS005G033082P05AtanP2 = N3.frac (240644505510104278292169693176724339990459681) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5b54ba5a325301cf
  have hBridge2 : q11EdgeS005G033082P05AtanP1 = N3.frac (15512720764266475969041) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_56d9b930630d5b88
  have hBridge3 : q11EdgeS005G033082P05AtanDown = N3.frac (124550073321) (1099511627776) := by simp only [q11EdgeS005G033082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (124550073321 : Int) * (124550073321 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15512720764266475969041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G033082P05AtanDown * q11EdgeS005G033082P05AtanDown) = N3.frac (15512720764266475969041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082P05AtanDown ^ 2) = (q11EdgeS005G033082P05AtanDown * q11EdgeS005G033082P05AtanDown) := pow_two q11EdgeS005G033082P05AtanDown
  have hBridge10 : (q11EdgeS005G033082P05AtanDown ^ 2) = N3.frac (15512720764266475969041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15512720764266475969041 : Int) * (15512720764266475969041 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (240644505510104278292169693176724339990459681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G033082P05AtanP1 * (q11EdgeS005G033082P05AtanDown ^ 2)) = N3.frac (240644505510104278292169693176724339990459681) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (240644505510104278292169693176724339990459681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (240644505510104278292169693176724339990459681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G033082P05AtanP1 * (q11EdgeS005G033082P05AtanDown ^ 2)) = q11EdgeS005G033082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082P05AtanDown ^ 2) 1 q11EdgeS005G033082P05AtanP1 q11EdgeS005G033082P05AtanP2 q11EdgeS005G033082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0bc15bc06bad3750 : q11EdgeS005G033082P05AtanP3 = N3.frac (3733051017433233027468372559528946649985878719518605176189514735921) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G033082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082P05AtanP3_exact : (q11EdgeS005G033082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G033082P05AtanP3 := by
  have hBridge1 : q11EdgeS005G033082P05AtanP3 = N3.frac (3733051017433233027468372559528946649985878719518605176189514735921) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0bc15bc06bad3750
  have hBridge2 : q11EdgeS005G033082P05AtanP2 = N3.frac (240644505510104278292169693176724339990459681) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5b54ba5a325301cf
  have hBridge3 : q11EdgeS005G033082P05AtanDown = N3.frac (124550073321) (1099511627776) := by simp only [q11EdgeS005G033082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (124550073321 : Int) * (124550073321 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15512720764266475969041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G033082P05AtanDown * q11EdgeS005G033082P05AtanDown) = N3.frac (15512720764266475969041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082P05AtanDown ^ 2) = (q11EdgeS005G033082P05AtanDown * q11EdgeS005G033082P05AtanDown) := pow_two q11EdgeS005G033082P05AtanDown
  have hBridge10 : (q11EdgeS005G033082P05AtanDown ^ 2) = N3.frac (15512720764266475969041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (240644505510104278292169693176724339990459681 : Int) * (15512720764266475969041 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (3733051017433233027468372559528946649985878719518605176189514735921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G033082P05AtanP2 * (q11EdgeS005G033082P05AtanDown ^ 2)) = N3.frac (3733051017433233027468372559528946649985878719518605176189514735921) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3733051017433233027468372559528946649985878719518605176189514735921 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (3733051017433233027468372559528946649985878719518605176189514735921 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G033082P05AtanP2 * (q11EdgeS005G033082P05AtanDown ^ 2)) = q11EdgeS005G033082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082P05AtanDown ^ 2) 2 q11EdgeS005G033082P05AtanP2 q11EdgeS005G033082P05AtanP3 q11EdgeS005G033082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_873646d7e488f97f : q11EdgeS005G033082P05AtanP4 = N3.frac (57909778032202608356209217113004717505063870636106976281742584198359452842762097686621761) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G033082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082P05AtanP4_exact : (q11EdgeS005G033082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G033082P05AtanP4 := by
  have hBridge1 : q11EdgeS005G033082P05AtanP4 = N3.frac (57909778032202608356209217113004717505063870636106976281742584198359452842762097686621761) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_873646d7e488f97f
  have hBridge2 : q11EdgeS005G033082P05AtanP3 = N3.frac (3733051017433233027468372559528946649985878719518605176189514735921) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0bc15bc06bad3750
  have hBridge3 : q11EdgeS005G033082P05AtanDown = N3.frac (124550073321) (1099511627776) := by simp only [q11EdgeS005G033082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (124550073321 : Int) * (124550073321 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15512720764266475969041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G033082P05AtanDown * q11EdgeS005G033082P05AtanDown) = N3.frac (15512720764266475969041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082P05AtanDown ^ 2) = (q11EdgeS005G033082P05AtanDown * q11EdgeS005G033082P05AtanDown) := pow_two q11EdgeS005G033082P05AtanDown
  have hBridge10 : (q11EdgeS005G033082P05AtanDown ^ 2) = N3.frac (15512720764266475969041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3733051017433233027468372559528946649985878719518605176189514735921 : Int) * (15512720764266475969041 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (57909778032202608356209217113004717505063870636106976281742584198359452842762097686621761 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G033082P05AtanP3 * (q11EdgeS005G033082P05AtanDown ^ 2)) = N3.frac (57909778032202608356209217113004717505063870636106976281742584198359452842762097686621761) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (57909778032202608356209217113004717505063870636106976281742584198359452842762097686621761 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (57909778032202608356209217113004717505063870636106976281742584198359452842762097686621761 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G033082P05AtanP3 * (q11EdgeS005G033082P05AtanDown ^ 2)) = q11EdgeS005G033082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082P05AtanDown ^ 2) 3 q11EdgeS005G033082P05AtanP3 q11EdgeS005G033082P05AtanP4 q11EdgeS005G033082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_7374748d6f29a22c : q11EdgeS005G033082P05AtanP5 = N3.frac (898338216134212027520407034802461070910282473663312929843398571585326737009967789254171329063013842104112901201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G033082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082P05AtanP5_exact : (q11EdgeS005G033082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G033082P05AtanP5 := by
  have hBridge1 : q11EdgeS005G033082P05AtanP5 = N3.frac (898338216134212027520407034802461070910282473663312929843398571585326737009967789254171329063013842104112901201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7374748d6f29a22c
  have hBridge2 : q11EdgeS005G033082P05AtanP4 = N3.frac (57909778032202608356209217113004717505063870636106976281742584198359452842762097686621761) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_873646d7e488f97f
  have hBridge3 : q11EdgeS005G033082P05AtanDown = N3.frac (124550073321) (1099511627776) := by simp only [q11EdgeS005G033082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (124550073321 : Int) * (124550073321 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15512720764266475969041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G033082P05AtanDown * q11EdgeS005G033082P05AtanDown) = N3.frac (15512720764266475969041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082P05AtanDown ^ 2) = (q11EdgeS005G033082P05AtanDown * q11EdgeS005G033082P05AtanDown) := pow_two q11EdgeS005G033082P05AtanDown
  have hBridge10 : (q11EdgeS005G033082P05AtanDown ^ 2) = N3.frac (15512720764266475969041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (57909778032202608356209217113004717505063870636106976281742584198359452842762097686621761 : Int) * (15512720764266475969041 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (898338216134212027520407034802461070910282473663312929843398571585326737009967789254171329063013842104112901201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G033082P05AtanP4 * (q11EdgeS005G033082P05AtanDown ^ 2)) = N3.frac (898338216134212027520407034802461070910282473663312929843398571585326737009967789254171329063013842104112901201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (898338216134212027520407034802461070910282473663312929843398571585326737009967789254171329063013842104112901201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (898338216134212027520407034802461070910282473663312929843398571585326737009967789254171329063013842104112901201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G033082P05AtanP4 * (q11EdgeS005G033082P05AtanDown ^ 2)) = q11EdgeS005G033082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082P05AtanDown ^ 2) 4 q11EdgeS005G033082P05AtanP4 q11EdgeS005G033082P05AtanP5 q11EdgeS005G033082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_72389d3130f0fe7f : q11EdgeS005G033082P05AtanP6 = N3.frac (13935669898759296276765285093458266318013354536184653769951834163910082953678889749195697375486993264391395152387723289323206367718241) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G033082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082P05AtanP6_exact : (q11EdgeS005G033082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G033082P05AtanP6 := by
  have hBridge1 : q11EdgeS005G033082P05AtanP6 = N3.frac (13935669898759296276765285093458266318013354536184653769951834163910082953678889749195697375486993264391395152387723289323206367718241) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_72389d3130f0fe7f
  have hBridge2 : q11EdgeS005G033082P05AtanP5 = N3.frac (898338216134212027520407034802461070910282473663312929843398571585326737009967789254171329063013842104112901201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7374748d6f29a22c
  have hBridge3 : q11EdgeS005G033082P05AtanDown = N3.frac (124550073321) (1099511627776) := by simp only [q11EdgeS005G033082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (124550073321 : Int) * (124550073321 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15512720764266475969041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G033082P05AtanDown * q11EdgeS005G033082P05AtanDown) = N3.frac (15512720764266475969041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082P05AtanDown ^ 2) = (q11EdgeS005G033082P05AtanDown * q11EdgeS005G033082P05AtanDown) := pow_two q11EdgeS005G033082P05AtanDown
  have hBridge10 : (q11EdgeS005G033082P05AtanDown ^ 2) = N3.frac (15512720764266475969041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (898338216134212027520407034802461070910282473663312929843398571585326737009967789254171329063013842104112901201 : Int) * (15512720764266475969041 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (13935669898759296276765285093458266318013354536184653769951834163910082953678889749195697375486993264391395152387723289323206367718241 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G033082P05AtanP5 * (q11EdgeS005G033082P05AtanDown ^ 2)) = N3.frac (13935669898759296276765285093458266318013354536184653769951834163910082953678889749195697375486993264391395152387723289323206367718241) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13935669898759296276765285093458266318013354536184653769951834163910082953678889749195697375486993264391395152387723289323206367718241 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (13935669898759296276765285093458266318013354536184653769951834163910082953678889749195697375486993264391395152387723289323206367718241 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G033082P05AtanP5 * (q11EdgeS005G033082P05AtanDown ^ 2)) = q11EdgeS005G033082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082P05AtanDown ^ 2) 5 q11EdgeS005G033082P05AtanP5 q11EdgeS005G033082P05AtanP6 q11EdgeS005G033082P05AtanP5_exact hBridge19
def q11EdgeS005G033082P05AtanSeries : QI := ⟨((1937753991556463627171408200733867684413907397424843020241501192481963663282123375707068505352270589207748821896479758187536564572898005855054593345259291257911 : Rat) / (5005 * 2 ^ 520)), ((1937753991573424458970643888560547717045687420248783577113654377354488468874098505104088993713985914798430466067089263659396163396496930753495344386312017826761 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS005G033082P05AtanShifted : QI := ⟨((586155004260831497873330213414301555074090433428754554717983734289765458819187394140899002577997205528126478894939387010225640519869232231093752471106122427843716321565208711 : Rat) / (477313995361328125 * 2 ^ 520)), ((586155004262449008843788625595739403571029561953853634796546156903838453925502474689208722807586724469200378657295199609362085266088227000468270540467933910381170260201705337 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS005G033082P05AtanPositive : QI := ⟨((1987330882233161761153207888611527091643351861816360427190985212726452340983908820045080826936845203473763713120244033102885605340548672489209926346044837661117154154481184903 : Rat) / (477313995361328125 * 2 ^ 520)), ((1987330882234779272131857960789225035169998997557770574147969782060748105725905837242051121991937420488432996288645420855292144013796886336285010599912727339770562733410094969 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS005G033082P05AtanValue : QI := ⟨((-1333730534625 : Rat) / 1099511627776), ((-1333730534623 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_8aa6af62e828f723 : q11EdgeS005G033082P05AtanSeries.lo = N3.frac (1937753991556463627171408200733867684413907397424843020241501192481963663282123375707068505352270589207748821896479758187536564572898005855054593345259291257911) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G033082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e403f4e8b9691b64 : q11EdgeS005G033082P05AtanSeries.hi = N3.frac (1937753991573424458970643888560547717045687420248783577113654377354488468874098505104088993713985914798430466067089263659396163396496930753495344386312017826761) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G033082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082P05AtanSeries_exact : atser q11EdgeS005G033082P05AtanRatio = q11EdgeS005G033082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G033082P05AtanRatio q11EdgeS005G033082P05AtanDown q11EdgeS005G033082P05AtanUp q11EdgeS005G033082P05AtanH0 q11EdgeS005G033082P05AtanP6 q11EdgeS005G033082P05AtanSeries
    q11EdgeS005G033082P05AtanDown_exact q11EdgeS005G033082P05AtanUp_exact q11EdgeS005G033082P05AtanH0_exact q11EdgeS005G033082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G033082P05AtanDown = N3.frac (124550073321) (1099511627776) := by simp only [q11EdgeS005G033082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G033082P05AtanUp = N3.frac (62275036661) (549755813888) := by simp only [q11EdgeS005G033082P05AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G033082P05AtanH0 = N3.frac (989946323764441524180751975923405846315124831387871422674017643134413857301744817880999340138750261426229160645032168304877) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8a05b3cf5497b896
  have hBridge7 : q11EdgeS005G033082P05AtanP6 = N3.frac (13935669898759296276765285093458266318013354536184653769951834163910082953678889749195697375486993264391395152387723289323206367718241) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_72389d3130f0fe7f
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (124550073321 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G033082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (124550073321 : Int) * (989946323764441524180751975923405846315124831387871422674017643134413857301744817880999340138750261426229160645032168304877 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (123297887208715596569329653058175824838588855420627147884169479334038858185290748288310259667033963373944759990887044216776042631886517 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G033082P05AtanDown * q11EdgeS005G033082P05AtanH0) = N3.frac (123297887208715596569329653058175824838588855420627147884169479334038858185290748288310259667033963373944759990887044216776042631886517) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (124550073321 : Int) * (13935669898759296276765285093458266318013354536184653769951834163910082953678889749195697375486993264391395152387723289323206367718241 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1735688707667722998201478567097695407362108010538966574642500011753433563931897964952199408894632279161781404671374903905464649566121004019148361 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G033082P05AtanDown * q11EdgeS005G033082P05AtanP6) = N3.frac (1735688707667722998201478567097695407362108010538966574642500011753433563931897964952199408894632279161781404671374903905464649566121004019148361) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1735688707667722998201478567097695407362108010538966574642500011753433563931897964952199408894632279161781404671374903905464649566121004019148361 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1735688707667722998201478567097695407362108010538966574642500011753433563931897964952199408894632279161781404671374903905464649566121004019148361 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G033082P05AtanDown * q11EdgeS005G033082P05AtanP6) / (13 : Rat)) = N3.frac (1735688707667722998201478567097695407362108010538966574642500011753433563931897964952199408894632279161781404671374903905464649566121004019148361) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((123297887208715596569329653058175824838588855420627147884169479334038858185290748288310259667033963373944759990887044216776042631886517 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1735688707667722998201478567097695407362108010538966574642500011753433563931897964952199408894632279161781404671374903905464649566121004019148361 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1937753991556463627171408200733867684413907397424843020241501192481963663282123375707068505352270589207748821896479758187536564572898005855054593345259291257911 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G033082P05AtanDown * q11EdgeS005G033082P05AtanH0) - ((q11EdgeS005G033082P05AtanDown * q11EdgeS005G033082P05AtanP6) / (13 : Rat))) = N3.frac (1937753991556463627171408200733867684413907397424843020241501192481963663282123375707068505352270589207748821896479758187536564572898005855054593345259291257911) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((123297887208715596569329653058175824838588855420627147884169479334038858185290748288310259667033963373944759990887044216776042631886517 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1735688707667722998201478567097695407362108010538966574642500011753433563931897964952199408894632279161781404671374903905464649566121004019148361 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1937753991557800107476312347442482822910572622888511843409616196744438388291173519551296066785283782752597688751434329869133523248905213635220506518354035495881 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G033082P05AtanDown * q11EdgeS005G033082P05AtanH0) + ((q11EdgeS005G033082P05AtanDown * q11EdgeS005G033082P05AtanP6) / (13 : Rat))) = N3.frac (1937753991557800107476312347442482822910572622888511843409616196744438388291173519551296066785283782752597688751434329869133523248905213635220506518354035495881) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((62275036661 : Int) * 1099511627776 - (124550073321 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G033082P05AtanUp - q11EdgeS005G033082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((1937753991557800107476312347442482822910572622888511843409616196744438388291173519551296066785283782752597688751434329869133523248905213635220506518354035495881 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1937753991573424458970643888560547717045687420248783577113654377354488468874098505104088993713985914798430466067089263659396163396496930753495344386312017826761 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G033082P05AtanDown * q11EdgeS005G033082P05AtanH0) + ((q11EdgeS005G033082P05AtanDown * q11EdgeS005G033082P05AtanP6) / (13 : Rat))) + (q11EdgeS005G033082P05AtanUp - q11EdgeS005G033082P05AtanDown)) = N3.frac (1937753991573424458970643888560547717045687420248783577113654377354488468874098505104088993713985914798430466067089263659396163396496930753495344386312017826761) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G033082P05AtanSeries.lo = N3.frac (1937753991556463627171408200733867684413907397424843020241501192481963663282123375707068505352270589207748821896479758187536564572898005855054593345259291257911) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8aa6af62e828f723
  have hBridge52 : q11EdgeS005G033082P05AtanSeries.hi = N3.frac (1937753991573424458970643888560547717045687420248783577113654377354488468874098505104088993713985914798430466067089263659396163396496930753495344386312017826761) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e403f4e8b9691b64
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (1937753991556463627171408200733867684413907397424843020241501192481963663282123375707068505352270589207748821896479758187536564572898005855054593345259291257911 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1937753991556463627171408200733867684413907397424843020241501192481963663282123375707068505352270589207748821896479758187536564572898005855054593345259291257911 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G033082P05AtanDown * q11EdgeS005G033082P05AtanH0) - ((q11EdgeS005G033082P05AtanDown * q11EdgeS005G033082P05AtanP6) / (13 : Rat))) = q11EdgeS005G033082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (1937753991573424458970643888560547717045687420248783577113654377354488468874098505104088993713985914798430466067089263659396163396496930753495344386312017826761 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1937753991573424458970643888560547717045687420248783577113654377354488468874098505104088993713985914798430466067089263659396163396496930753495344386312017826761 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G033082P05AtanDown * q11EdgeS005G033082P05AtanH0) + ((q11EdgeS005G033082P05AtanDown * q11EdgeS005G033082P05AtanP6) / (13 : Rat))) + (q11EdgeS005G033082P05AtanUp - q11EdgeS005G033082P05AtanDown)) = q11EdgeS005G033082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_1dae78795acc33ec : q11EdgeS005G033082P05AtanShifted.lo = N3.frac (586155004260831497873330213414301555074090433428754554717983734289765458819187394140899002577997205528126478894939387010225640519869232231093752471106122427843716321565208711) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G033082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9f42de77b36e0c81 : q11EdgeS005G033082P05AtanShifted.hi = N3.frac (586155004262449008843788625595739403571029561953853634796546156903838453925502474689208722807586724469200378657295199609362085266088227000468270540467933910381170260201705337) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G033082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082P05AtanShifted_exact : atanS q11EdgeS005G033082P05AtanReduced = q11EdgeS005G033082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G033082P05AtanReduced q11EdgeS005G033082P05AtanRatio q11EdgeS005G033082P05AtanIndex q11EdgeS005G033082P05AtanSeries q11EdgeS005G033082P05AtanShifted
    q11EdgeS005G033082P05AtanIndex_exact q11EdgeS005G033082P05AtanRatio_exact q11EdgeS005G033082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G033082P05AtanSeries.lo = N3.frac (1937753991556463627171408200733867684413907397424843020241501192481963663282123375707068505352270589207748821896479758187536564572898005855054593345259291257911) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8aa6af62e828f723
  have hBridge9 : q11EdgeS005G033082P05AtanSeries.hi = N3.frac (1937753991573424458970643888560547717045687420248783577113654377354488468874098505104088993713985914798430466067089263659396163396496930753495344386312017826761) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e403f4e8b9691b64
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1937753991556463627171408200733867684413907397424843020241501192481963663282123375707068505352270589207748821896479758187536564572898005855054593345259291257911 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (586155004260831497873330213414301555074090433428754554717983734289765458819187394140899002577997205528126478894939387010225640519869232231093752471106122427843716321565208711 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G033082P05AtanSeries.lo) = N3.frac (586155004260831497873330213414301555074090433428754554717983734289765458819187394140899002577997205528126478894939387010225640519869232231093752471106122427843716321565208711) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1937753991573424458970643888560547717045687420248783577113654377354488468874098505104088993713985914798430466067089263659396163396496930753495344386312017826761 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (586155004262449008843788625595739403571029561953853634796546156903838453925502474689208722807586724469200378657295199609362085266088227000468270540467933910381170260201705337 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G033082P05AtanSeries.hi) = N3.frac (586155004262449008843788625595739403571029561953853634796546156903838453925502474689208722807586724469200378657295199609362085266088227000468270540467933910381170260201705337) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G033082P05AtanShifted.lo = N3.frac (586155004260831497873330213414301555074090433428754554717983734289765458819187394140899002577997205528126478894939387010225640519869232231093752471106122427843716321565208711) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1dae78795acc33ec
  have hBridge21 : q11EdgeS005G033082P05AtanShifted.hi = N3.frac (586155004262449008843788625595739403571029561953853634796546156903838453925502474689208722807586724469200378657295199609362085266088227000468270540467933910381170260201705337) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9f42de77b36e0c81
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (586155004260831497873330213414301555074090433428754554717983734289765458819187394140899002577997205528126478894939387010225640519869232231093752471106122427843716321565208711 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (586155004260831497873330213414301555074090433428754554717983734289765458819187394140899002577997205528126478894939387010225640519869232231093752471106122427843716321565208711 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G033082P05AtanSeries.lo) = q11EdgeS005G033082P05AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (586155004262449008843788625595739403571029561953853634796546156903838453925502474689208722807586724469200378657295199609362085266088227000468270540467933910381170260201705337 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (586155004262449008843788625595739403571029561953853634796546156903838453925502474689208722807586724469200378657295199609362085266088227000468270540467933910381170260201705337 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G033082P05AtanSeries.hi) = q11EdgeS005G033082P05AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G033082P05AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_d79d0ddabd481a16 : q11EdgeS005G033082P05AtanPositive.lo = N3.frac (1987330882233161761153207888611527091643351861816360427190985212726452340983908820045080826936845203473763713120244033102885605340548672489209926346044837661117154154481184903) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G033082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5f63ae676442b022 : q11EdgeS005G033082P05AtanPositive.hi = N3.frac (1987330882234779272131857960789225035169998997557770574147969782060748105725905837242051121991937420488432996288645420855292144013796886336285010599912727339770562733410094969) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G033082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082P05AtanPositive_exact : atanP q11EdgeS005G033082P05AtanMagnitude = q11EdgeS005G033082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G033082P05AtanMagnitude q11EdgeS005G033082P05AtanReduced q11EdgeS005G033082P05AtanShifted q11EdgeS005G033082P05AtanPositive
    q11EdgeS005G033082P05AtanReduced_exact q11EdgeS005G033082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G033082P05AtanMagnitude = N3.frac (95170125082800682654283) (35580804988975000000000) := by simp only [q11EdgeS005G033082P05AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (35580804988975000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 35580804988975000000000 < (95170125082800682654283 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G033082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G033082P05AtanShifted.lo = N3.frac (586155004260831497873330213414301555074090433428754554717983734289765458819187394140899002577997205528126478894939387010225640519869232231093752471106122427843716321565208711) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1dae78795acc33ec
  have hBridge24 : q11EdgeS005G033082P05AtanShifted.hi = N3.frac (586155004262449008843788625595739403571029561953853634796546156903838453925502474689208722807586724469200378657295199609362085266088227000468270540467933910381170260201705337) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9f42de77b36e0c81
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (586155004262449008843788625595739403571029561953853634796546156903838453925502474689208722807586724469200378657295199609362085266088227000468270540467933910381170260201705337 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1987330882233161761153207888611527091643351861816360427190985212726452340983908820045080826936845203473763713120244033102885605340548672489209926346044837661117154154481184903 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G033082P05AtanShifted.hi) = N3.frac (1987330882233161761153207888611527091643351861816360427190985212726452340983908820045080826936845203473763713120244033102885605340548672489209926346044837661117154154481184903) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (586155004260831497873330213414301555074090433428754554717983734289765458819187394140899002577997205528126478894939387010225640519869232231093752471106122427843716321565208711 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1987330882234779272131857960789225035169998997557770574147969782060748105725905837242051121991937420488432996288645420855292144013796886336285010599912727339770562733410094969 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G033082P05AtanShifted.lo) = N3.frac (1987330882234779272131857960789225035169998997557770574147969782060748105725905837242051121991937420488432996288645420855292144013796886336285010599912727339770562733410094969) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G033082P05AtanPositive.lo = N3.frac (1987330882233161761153207888611527091643351861816360427190985212726452340983908820045080826936845203473763713120244033102885605340548672489209926346044837661117154154481184903) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d79d0ddabd481a16
  have hBridge46 : q11EdgeS005G033082P05AtanPositive.hi = N3.frac (1987330882234779272131857960789225035169998997557770574147969782060748105725905837242051121991937420488432996288645420855292144013796886336285010599912727339770562733410094969) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5f63ae676442b022
  have hInt47 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (1987330882233161761153207888611527091643351861816360427190985212726452340983908820045080826936845203473763713120244033102885605340548672489209926346044837661117154154481184903 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1987330882233161761153207888611527091643351861816360427190985212726452340983908820045080826936845203473763713120244033102885605340548672489209926346044837661117154154481184903 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G033082P05AtanShifted.hi) = q11EdgeS005G033082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (1987330882234779272131857960789225035169998997557770574147969782060748105725905837242051121991937420488432996288645420855292144013796886336285010599912727339770562733410094969 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1987330882234779272131857960789225035169998997557770574147969782060748105725905837242051121991937420488432996288645420855292144013796886336285010599912727339770562733410094969 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G033082P05AtanShifted.lo) = q11EdgeS005G033082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G033082P05AtanValue_exact : atanI q11EdgeS005G033082P05AtanArgument = q11EdgeS005G033082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G033082P05AtanArgument q11EdgeS005G033082P05AtanMagnitude q11EdgeS005G033082P05AtanPositive q11EdgeS005G033082P05AtanValue
    q11EdgeS005G033082P05AtanMagnitude_exact q11EdgeS005G033082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G033082P05AtanArgument = N3.frac (-95170125082800682654283) (35580804988975000000000) := by simp only [q11EdgeS005G033082P05AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (35580804988975000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-95170125082800682654283 : Int) * 1 < (0 : Int) * 35580804988975000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G033082P05AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G033082P05AtanPositive.lo = N3.frac (1987330882233161761153207888611527091643351861816360427190985212726452340983908820045080826936845203473763713120244033102885605340548672489209926346044837661117154154481184903) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d79d0ddabd481a16
  have hBridge10 : q11EdgeS005G033082P05AtanPositive.hi = N3.frac (1987330882234779272131857960789225035169998997557770574147969782060748105725905837242051121991937420488432996288645420855292144013796886336285010599912727339770562733410094969) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5f63ae676442b022
  have hBridge11 : (-q11EdgeS005G033082P05AtanPositive.hi) = N3.frac (-1987330882234779272131857960789225035169998997557770574147969782060748105725905837242051121991937420488432996288645420855292144013796886336285010599912727339770562733410094969) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (1987330882234779272131857960789225035169998997557770574147969782060748105725905837242051121991937420488432996288645420855292144013796886336285010599912727339770562733410094969) (((477313995361328125 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : (-1333730534625 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (-1987330882234779272131857960789225035169998997557770574147969782060748105725905837242051121991937420488432996288645420855292144013796886336285010599912727339770562733410094969 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 164090803389524276198649551083477635548396480268809215416736992506644017157909557041416508144201335291726268874267176662784115708371240510571611656282346620742541284061741056 rfl
  have hInt14 : (-1987330882234779272131857960789225035169998997557770574147969782060748105725905837242051121991937420488432996288645420855292144013796886336285010599912727339770562733410094969 : Int) * 1099511627776 < ((-1333730534625 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1474241195862494729742951892178735740136032863775744711719650337225470947942630057677660173064913695362292516531576638877329121192844398712619316402200341379257458715938258943 rfl
  have hBridge15 : (rdn (-q11EdgeS005G033082P05AtanPositive.hi)) = N3.frac (-1333730534625) 1099511627776 := root129_rdn_cert (-1333730534625 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G033082P05AtanPositive.lo) = N3.frac (-1987330882233161761153207888611527091643351861816360427190985212726452340983908820045080826936845203473763713120244033102885605340548672489209926346044837661117154154481184903) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (1987330882233161761153207888611527091643351861816360427190985212726452340983908820045080826936845203473763713120244033102885605340548672489209926346044837661117154154481184903) (((477313995361328125 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((-1333730534623 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (-1987330882233161761153207888611527091643351861816360427190985212726452340983908820045080826936845203473763713120244033102885605340548672489209926346044837661117154154481184903 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 304230933218596913457603119252778510469866426541732169546218656870418099234843873865786954522753111433796058854286759051709871089224625750010488231998484969671422537233334271 rfl
  have hInt19 : (-1987330882233161761153207888611527091643351861816360427190985212726452340983908820045080826936845203473763713120244033102885605340548672489209926346044837661117154154481184903 : Int) * 1099511627776 ≤ (-1333730534623 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1334101066033422092483998324009434865214562917502821757590168672861696865865695740853289726686361919220222726551557056488403365811991013473180439826484203030328577462766665728 rfl
  have hBridge20 : (rup (-q11EdgeS005G033082P05AtanPositive.lo)) = N3.frac (-1333730534623) 1099511627776 := root129_rup_cert (-1333730534623 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G033082P05AtanValue.lo = N3.frac (-1333730534625) (1099511627776) := by simp only [q11EdgeS005G033082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G033082P05AtanValue.hi = N3.frac (-1333730534623) (1099511627776) := by simp only [q11EdgeS005G033082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-1333730534625 : Int) * 1099511627776 = (-1333730534625 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G033082P05AtanPositive.hi)) = q11EdgeS005G033082P05AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-1333730534623 : Int) * 1099511627776 = (-1333730534623 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G033082P05AtanPositive.lo)) = q11EdgeS005G033082P05AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G033082P05 : EV := ⟨⟨((275261540913 : Rat) / 549755813888), ((137630770457 : Rat) / 274877906944)⟩, ⟨((13910791437 : Rat) / 549755813888), ((27821582875 : Rat) / 1099511627776)⟩, ⟨((-1333730534625 : Rat) / 1099511627776), ((-1333730534623 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G033082P05AtU_exact : edge q11EdgeS005G033082P05U q11EdgeS005G033082Y = q11EdgeS005G033082P05 := by
  refine q11Edge082_exact q11EdgeS005G033082P05U q11EdgeS005G033082Y q11EdgeS005G033082P05LogArgument q11EdgeS005G033082P05AtanArgument q11EdgeS005G033082P05LogValue q11EdgeS005G033082P05AtanValue q11EdgeS005G033082P05
    q11EdgeS005G033082P05LogArgument_exact q11EdgeS005G033082P05AtanArgument_exact q11EdgeS005G033082P05LogValue_exact q11EdgeS005G033082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G033082P05U = N3.frac (-95170125082800682654283) (99065182484198871102500) := by simp only [q11EdgeS005G033082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G033082Y = N3.frac (14232321995590000000) (39626072993679548441) := by simp only [q11EdgeS005G033082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (99065182484198871102500 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-95170125082800682654283 : Int) * 1 < (0 : Int) * 99065182484198871102500 := by decide +kernel
  have hBridge19 : q11EdgeS005G033082P05U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (39626072993679548441 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 39626072993679548441 ≤ (14232321995590000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G033082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G033082P05LogValue.lo = N3.frac (13910791437) (274877906944) := by simp only [q11EdgeS005G033082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G033082P05LogValue.hi = N3.frac (27821582875) (549755813888) := by simp only [q11EdgeS005G033082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (13910791437 : Int) * (549755813888 : Int) = (13910791437 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082P05LogValue.lo) = N3.frac (13910791437) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (27821582875 : Int) * (1099511627776 : Int) = (27821582875 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082P05LogValue.hi) = N3.frac (27821582875) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G033082P05AtanValue.lo = N3.frac (-1333730534625) (1099511627776) := by simp only [q11EdgeS005G033082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G033082P05AtanValue.hi = N3.frac (-1333730534623) (1099511627776) := by simp only [q11EdgeS005G033082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((27821582875 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-1071690044901 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082P05LogValue.hi) - (1 : Rat)) = N3.frac (-1071690044901) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (99065182484198871102500 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (108923320049127984165211382743040000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-95170125082800682654283 : Int) * (-1071690044901 : Int) * (108923320049127984165211382743040000 : Int) = (101992875623220449936602000129960983 : Int) * 99065182484198871102500 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G033082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082P05LogValue.hi) - (1 : Rat))) = N3.frac (101992875623220449936602000129960983) (108923320049127984165211382743040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (39626072993679548441 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (340385375153524950516285571072 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (14232321995590000000 : Int) * (-1333730534625 : Int) * (340385375153524950516285571072 : Int) = (-148297518938542168689873046875 : Int) * 39626072993679548441 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G033082Y * q11EdgeS005G033082P05AtanValue.lo) = N3.frac (-148297518938542168689873046875) (340385375153524950516285571072) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (108923320049127984165211382743040000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (340385375153524950516285571072 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (108923320049127984165211382743040000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((101992875623220449936602000129960983 : Int) * 340385375153524950516285571072 + (-148297518938542168689873046875 : Int) * 108923320049127984165211382743040000) * (108923320049127984165211382743040000 : Int) = (54537669562886955955842625129960983 : Int) * 108923320049127984165211382743040000 * 340385375153524950516285571072 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G033082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS005G033082Y * q11EdgeS005G033082P05AtanValue.lo)) = N3.frac (54537669562886955955842625129960983) (108923320049127984165211382743040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((13910791437 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-535845022451 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082P05LogValue.lo) - (1 : Rat)) = N3.frac (-535845022451) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (99065182484198871102500 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (54461660024563992082605691371520000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-95170125082800682654283 : Int) * (-535845022451 : Int) * (54461660024563992082605691371520000 : Int) = (50996437811657810030842400406307633 : Int) * 99065182484198871102500 * 549755813888 := by decide +kernel
  have hBridge67 : (q11EdgeS005G033082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082P05LogValue.lo) - (1 : Rat))) = N3.frac (50996437811657810030842400406307633) (54461660024563992082605691371520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (39626072993679548441 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (340385375153524950516285571072 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (14232321995590000000 : Int) * (-1333730534623 : Int) * (340385375153524950516285571072 : Int) = (-148297518938319788658691953125 : Int) * 39626072993679548441 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G033082Y * q11EdgeS005G033082P05AtanValue.hi) = N3.frac (-148297518938319788658691953125) (340385375153524950516285571072) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (54461660024563992082605691371520000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (340385375153524950516285571072 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (54461660024563992082605691371520000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((50996437811657810030842400406307633 : Int) * 340385375153524950516285571072 + (-148297518938319788658691953125 : Int) * 54461660024563992082605691371520000) * (54461660024563992082605691371520000 : Int) = (27268834781526643845451687906307633 : Int) * 54461660024563992082605691371520000 * 340385375153524950516285571072 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G033082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS005G033082Y * q11EdgeS005G033082P05AtanValue.hi)) = N3.frac (27268834781526643845451687906307633) (54461660024563992082605691371520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (108923320049127984165211382743040000 : Nat) := by decide +kernel
  have hInt79 : (550523081826 : Int) * 108923320049127984165211382743040000 ≤ (54537669562886955955842625129960983 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (54537669562886955955842625129960983 : Int) * 1099511627776 < ((550523081826 : Int)+1) * 108923320049127984165211382743040000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G033082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS005G033082Y * q11EdgeS005G033082P05AtanValue.lo))) = N3.frac (550523081826) 1099511627776 := root129_rdn_cert (550523081826 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (54461660024563992082605691371520000 : Nat) := by decide +kernel
  have hInt83 : ((550523081828 : Int)-1) * 54461660024563992082605691371520000 < (27268834781526643845451687906307633 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (27268834781526643845451687906307633 : Int) * 1099511627776 ≤ (550523081828 : Int) * 54461660024563992082605691371520000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G033082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS005G033082Y * q11EdgeS005G033082P05AtanValue.hi))) = N3.frac (550523081828) 1099511627776 := root129_rup_cert (550523081828 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G033082P05.g.lo = N3.frac (275261540913) (549755813888) := by simp only [q11EdgeS005G033082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (550523081826 : Int) * 549755813888 = (275261540913 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G033082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS005G033082Y * q11EdgeS005G033082P05AtanValue.lo))) = q11EdgeS005G033082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G033082P05.g.hi = N3.frac (137630770457) (274877906944) := by simp only [q11EdgeS005G033082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (550523081828 : Int) * 274877906944 = (137630770457 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G033082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS005G033082Y * q11EdgeS005G033082P05AtanValue.hi))) = q11EdgeS005G033082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G033082P05.l.lo = N3.frac (13910791437) (549755813888) := by simp only [q11EdgeS005G033082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (13910791437 : Int) * 549755813888 = (13910791437 : Int) * 549755813888 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082P05LogValue.lo) = q11EdgeS005G033082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G033082P05.l.hi = N3.frac (27821582875) (1099511627776) := by simp only [q11EdgeS005G033082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (27821582875 : Int) * 1099511627776 = (27821582875 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082P05LogValue.hi) = q11EdgeS005G033082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G033082P05.a.lo = N3.frac (-1333730534625) (1099511627776) := by simp only [q11EdgeS005G033082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-1333730534625 : Int) * 1099511627776 = (-1333730534625 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G033082P05AtanValue.lo = q11EdgeS005G033082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G033082P05.a.hi = N3.frac (-1333730534623) (1099511627776) := by simp only [q11EdgeS005G033082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-1333730534623 : Int) * 1099511627776 = (-1333730534623 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G033082P05AtanValue.hi = q11EdgeS005G033082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G033082P05_exact : edge (q11EdgeS005G033082X - pinnedEdge 5) q11EdgeS005G033082Y = q11EdgeS005G033082P05 := by
  rw [q11EdgeS005G033082P05U_exact]
  exact q11EdgeS005G033082P05AtU_exact

end Li2Lean.P0.Q11Data
end
