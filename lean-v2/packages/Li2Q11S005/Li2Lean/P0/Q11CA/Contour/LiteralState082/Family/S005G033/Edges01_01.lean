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

def q11EdgeS005G033082P01U : Rat := ((-45637533840701247103033 : Rat) / 99065182484198871102500)
def q11EdgeS005G033082P01LogArgument : Rat := ((3348778178724619772261783380772952174917799089 : Rat) / 9813910380627622814375953086935409565506250000)
def q11EdgeS005G033082P01AtanArgument : Rat := ((-45637533840701247103033 : Rat) / 35580804988975000000000)
theorem q11EdgeS005G033082P01U_exact : q11EdgeS005G033082X - pinnedEdge 1 = q11EdgeS005G033082P01U := by
  have hBridge1 : q11EdgeS005G033082X = N3.frac (-16976180818253340879191) (198130364968397742205000) := by simp only [q11EdgeS005G033082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (198130364968397742205000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (99065182484198871102500 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-16976180818253340879191 : Int) * 32 - (12 : Int) * 198130364968397742205000) * (99065182484198871102500 : Int) = (-45637533840701247103033 : Int) * 198130364968397742205000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G033082X - pinnedEdge 1) = N3.frac (-45637533840701247103033) (99065182484198871102500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G033082P01U = N3.frac (-45637533840701247103033) (99065182484198871102500) := by simp only [q11EdgeS005G033082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (99065182484198871102500 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (99065182484198871102500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-45637533840701247103033 : Int) * 99065182484198871102500 = (-45637533840701247103033 : Int) * 99065182484198871102500 := by decide +kernel
  have hBridge12 : (q11EdgeS005G033082X - pinnedEdge 1) = q11EdgeS005G033082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G033082P01LogArgument_exact : q11EdgeS005G033082P01U ^ 2 + q11EdgeS005G033082Y ^ 2 = q11EdgeS005G033082P01LogArgument := by
  have hBridge1 : q11EdgeS005G033082P01U = N3.frac (-45637533840701247103033) (99065182484198871102500) := by simp only [q11EdgeS005G033082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (99065182484198871102500 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (99065182484198871102500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (9813910380627622814375953086935409565506250000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-45637533840701247103033 : Int) * (-45637533840701247103033 : Int) * (9813910380627622814375953086935409565506250000 : Int) = (2082784495061151522390232755772952174917799089 : Int) * 99065182484198871102500 * 99065182484198871102500 := by decide +kernel
  have hBridge6 : (q11EdgeS005G033082P01U * q11EdgeS005G033082P01U) = N3.frac (2082784495061151522390232755772952174917799089) (9813910380627622814375953086935409565506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P01U ^ 2) = (q11EdgeS005G033082P01U * q11EdgeS005G033082P01U) := pow_two q11EdgeS005G033082P01U
  have hBridge8 : (q11EdgeS005G033082P01U ^ 2) = N3.frac (2082784495061151522390232755772952174917799089) (9813910380627622814375953086935409565506250000) := hBridge7.trans hBridge6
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
  have hInt20 : ((2082784495061151522390232755772952174917799089 : Int) * 1570225660900419650300152493909665530481 + (202558989386154919979448100000000000000 : Int) * 9813910380627622814375953086935409565506250000) * (9813910380627622814375953086935409565506250000 : Int) = (3348778178724619772261783380772952174917799089 : Int) * 9813910380627622814375953086935409565506250000 * 1570225660900419650300152493909665530481 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G033082P01U ^ 2) + (q11EdgeS005G033082Y ^ 2)) = N3.frac (3348778178724619772261783380772952174917799089) (9813910380627622814375953086935409565506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G033082P01LogArgument = N3.frac (3348778178724619772261783380772952174917799089) (9813910380627622814375953086935409565506250000) := by simp only [q11EdgeS005G033082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (9813910380627622814375953086935409565506250000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (9813910380627622814375953086935409565506250000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3348778178724619772261783380772952174917799089 : Int) * 9813910380627622814375953086935409565506250000 = (3348778178724619772261783380772952174917799089 : Int) * 9813910380627622814375953086935409565506250000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G033082P01U ^ 2) + (q11EdgeS005G033082Y ^ 2)) = q11EdgeS005G033082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G033082P01AtanArgument_exact : q11EdgeS005G033082P01U / q11EdgeS005G033082Y = q11EdgeS005G033082P01AtanArgument := by
  have hBridge1 : q11EdgeS005G033082P01U = N3.frac (-45637533840701247103033) (99065182484198871102500) := by simp only [q11EdgeS005G033082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G033082Y = N3.frac (14232321995590000000) (39626072993679548441) := by simp only [q11EdgeS005G033082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (99065182484198871102500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (39626072993679548441 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (35580804988975000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (14232321995590000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-45637533840701247103033 : Int) * 39626072993679548441 * (35580804988975000000000 : Int) = (-45637533840701247103033 : Int) * 99065182484198871102500 * (14232321995590000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G033082P01U / q11EdgeS005G033082Y) = N3.frac (-45637533840701247103033) (35580804988975000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G033082P01AtanArgument = N3.frac (-45637533840701247103033) (35580804988975000000000) := by simp only [q11EdgeS005G033082P01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (35580804988975000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (35580804988975000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-45637533840701247103033 : Int) * 35580804988975000000000 = (-45637533840701247103033 : Int) * 35580804988975000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G033082P01U / q11EdgeS005G033082Y) = q11EdgeS005G033082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G033082P01LogK : Int := -1
def q11EdgeS005G033082P01LogDown : Rat := ((375183836365 : Rat) / 549755813888)
def q11EdgeS005G033082P01LogUp : Rat := ((750367672731 : Rat) / 1099511627776)
def q11EdgeS005G033082P01LogY : Rat := ((-174571977523 : Rat) / 924939650253)
theorem q11EdgeS005G033082P01LogK_exact : logRed q11EdgeS005G033082P01LogArgument = q11EdgeS005G033082P01LogK := by
  have hBridge1 : q11EdgeS005G033082P01LogArgument = N3.frac (3348778178724619772261783380772952174917799089) (9813910380627622814375953086935409565506250000) := by simp only [q11EdgeS005G033082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (9813910380627622814375953086935409565506250000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (4532724201867266427265746007162469514774183809 : Int) * 3348778178724619772261783380772952174917799089 + (-1546691105652763421538606397273116014439360339 : Int) * 9813910380627622814375953086935409565506250000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G033082P01LogArgument.num = (3348778178724619772261783380772952174917799089 : Int) ∧ q11EdgeS005G033082P01LogArgument.den = (9813910380627622814375953086935409565506250000 : Nat) := N3.canonical hInt2 (4532724201867266427265746007162469514774183809) (-1546691105652763421538606397273116014439360339) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 151 ≤ 3348778178724619772261783380772952174917799089 := by decide +kernel
  have hInt6 : (3348778178724619772261783380772952174917799089 : Nat) < 2 ^ (151 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 3348778178724619772261783380772952174917799089 = 151 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 152 ≤ 9813910380627622814375953086935409565506250000 := by decide +kernel
  have hInt9 : (9813910380627622814375953086935409565506250000 : Nat) < 2 ^ (152 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 9813910380627622814375953086935409565506250000 = 152 := N3.log2 hInt8 hInt9
  have hInt11 : (-1 : Int) < 0 := by decide +kernel
  have hInt12 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge13 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge13]
  have hBridge16 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge15
  have hBridge17 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge16.trans hBridge14
  have hInt18 : (9813910380627622814375953086935409565506250000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4906955190313811407187976543467704782753125000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3348778178724619772261783380772952174917799089 : Int) * 2 * (4906955190313811407187976543467704782753125000 : Int) = (3348778178724619772261783380772952174917799089 : Int) * 9813910380627622814375953086935409565506250000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G033082P01LogArgument / pow2z (-1 : Int)) = N3.frac (3348778178724619772261783380772952174917799089) (4906955190313811407187976543467704782753125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hBridge24 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge25 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge31 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge24 hBridge25).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
  have hBridge32 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge33 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt34 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge39 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge33).trans (N3.div hInt34 hInt37 hInt35 hInt36 hInt38)
  have hInt40 : 0 < (4906955190313811407187976543467704782753125000 : Int) := by decide +kernel
  have hInt41 : 0 < (3 : Int) := by decide +kernel
  have hInt42 : (3348778178724619772261783380772952174917799089 : Int) * 3 ≤ (4 : Int) * 4906955190313811407187976543467704782753125000 := by decide +kernel
  have hBridge43 : (q11EdgeS005G033082P01LogArgument / pow2z (-1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := by decide +kernel
  have hInt45 : 0 < (4906955190313811407187976543467704782753125000 : Int) := by decide +kernel
  have hInt46 : (2 : Int) * 4906955190313811407187976543467704782753125000 ≤ (3348778178724619772261783380772952174917799089 : Int) * 3 := by decide +kernel
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G033082P01LogArgument / pow2z (-1 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (151 : Int) - 152 = -1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G033082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G033082P01LogArgument.den : Int) = -1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 3348778178724619772261783380772952174917799089 : Int) - (Nat.log2 9813910380627622814375953086935409565506250000 : Int)) = -1
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS005G033082P01LogArgument (-1) he hBridge43 hBridge47
theorem q11EdgeS005G033082P01LogDown_exact : rdn (q11EdgeS005G033082P01LogArgument / pow2z q11EdgeS005G033082P01LogK) = q11EdgeS005G033082P01LogDown := by
  have hInt1 : (-1 : Int) < 0 := by decide +kernel
  have hInt2 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge3 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge3]
  have hBridge6 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge5
  have hBridge7 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS005G033082P01LogK = pow2z (-1 : Int) := by simp only [q11EdgeS005G033082P01LogK]
  have hBridge9 : pow2z q11EdgeS005G033082P01LogK = N3.frac (1) (2) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS005G033082P01LogArgument = N3.frac (3348778178724619772261783380772952174917799089) (9813910380627622814375953086935409565506250000) := by simp only [q11EdgeS005G033082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (9813910380627622814375953086935409565506250000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4906955190313811407187976543467704782753125000 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3348778178724619772261783380772952174917799089 : Int) * 2 * (4906955190313811407187976543467704782753125000 : Int) = (3348778178724619772261783380772952174917799089 : Int) * 9813910380627622814375953086935409565506250000 * (1 : Int) := by decide +kernel
  have hBridge16 : (q11EdgeS005G033082P01LogArgument / pow2z q11EdgeS005G033082P01LogK) = N3.frac (3348778178724619772261783380772952174917799089) (4906955190313811407187976543467704782753125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (4906955190313811407187976543467704782753125000 : Nat) := by decide +kernel
  have hInt18 : (750367672730 : Int) * 4906955190313811407187976543467704782753125000 ≤ (3348778178724619772261783380772952174917799089 : Int) * 1099511627776 := by decide +kernel
  have hInt19 : (3348778178724619772261783380772952174917799089 : Int) * 1099511627776 < ((750367672730 : Int)+1) * 4906955190313811407187976543467704782753125000 := by decide +kernel
  have hBridge20 : (rdn (q11EdgeS005G033082P01LogArgument / pow2z q11EdgeS005G033082P01LogK)) = N3.frac (750367672730) 1099511627776 := root129_rdn_cert (750367672730 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G033082P01LogDown = N3.frac (375183836365) (549755813888) := by simp only [q11EdgeS005G033082P01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (750367672730 : Int) * 549755813888 = (375183836365 : Int) * 1099511627776 := by decide +kernel
  have hBridge25 : (rdn (q11EdgeS005G033082P01LogArgument / pow2z q11EdgeS005G033082P01LogK)) = q11EdgeS005G033082P01LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS005G033082P01LogUp_exact : rup (q11EdgeS005G033082P01LogArgument / pow2z q11EdgeS005G033082P01LogK) = q11EdgeS005G033082P01LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (2 : Int) := by decide +kernel
  have hBridge8 : ((1 : Rat) / (2 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-1 : Int) < 0 := by decide +kernel
  have hInt10 : (-(-1 : Int)).toNat = 1 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 1 = 2 := by decide +kernel
  have hBridge12 : (2 : Rat) ^ 1 = 2 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-1 : Int) = ((1 : Rat) / (2 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS005G033082P01LogK = pow2z (-1 : Int) := by simp only [q11EdgeS005G033082P01LogK]
  have hBridge16 : pow2z q11EdgeS005G033082P01LogK = N3.frac (1) (2) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS005G033082P01LogArgument = N3.frac (3348778178724619772261783380772952174917799089) (9813910380627622814375953086935409565506250000) := by simp only [q11EdgeS005G033082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt18 : (9813910380627622814375953086935409565506250000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4906955190313811407187976543467704782753125000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3348778178724619772261783380772952174917799089 : Int) * 2 * (4906955190313811407187976543467704782753125000 : Int) = (3348778178724619772261783380772952174917799089 : Int) * 9813910380627622814375953086935409565506250000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G033082P01LogArgument / pow2z q11EdgeS005G033082P01LogK) = N3.frac (3348778178724619772261783380772952174917799089) (4906955190313811407187976543467704782753125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (4906955190313811407187976543467704782753125000 : Nat) := by decide +kernel
  have hInt25 : ((750367672731 : Int)-1) * 4906955190313811407187976543467704782753125000 < (3348778178724619772261783380772952174917799089 : Int) * 1099511627776 := by decide +kernel
  have hInt26 : (3348778178724619772261783380772952174917799089 : Int) * 1099511627776 ≤ (750367672731 : Int) * 4906955190313811407187976543467704782753125000 := by decide +kernel
  have hBridge27 : (rup (q11EdgeS005G033082P01LogArgument / pow2z q11EdgeS005G033082P01LogK)) = N3.frac (750367672731) 1099511627776 := root129_rup_cert (750367672731 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS005G033082P01LogUp = N3.frac (750367672731) (1099511627776) := by simp only [q11EdgeS005G033082P01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt29 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (750367672731 : Int) * 1099511627776 = (750367672731 : Int) * 1099511627776 := by decide +kernel
  have hBridge32 : (rup (q11EdgeS005G033082P01LogArgument / pow2z q11EdgeS005G033082P01LogK)) = q11EdgeS005G033082P01LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS005G033082P01LogY_exact : logCoordinate q11EdgeS005G033082P01LogDown = q11EdgeS005G033082P01LogY := by
  have hBridge1 : q11EdgeS005G033082P01LogDown = N3.frac (375183836365) (549755813888) := by simp only [q11EdgeS005G033082P01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((375183836365 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-174571977523 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G033082P01LogDown - (1 : Rat)) = N3.frac (-174571977523) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((375183836365 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (924939650253 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G033082P01LogDown + (1 : Rat)) = N3.frac (924939650253) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (924939650253 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (924939650253 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-174571977523 : Int) * 549755813888 * (924939650253 : Int) = (-174571977523 : Int) * 549755813888 * (924939650253 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G033082P01LogDown - (1 : Rat)) / (q11EdgeS005G033082P01LogDown + (1 : Rat))) = N3.frac (-174571977523) (924939650253) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G033082P01LogDown = ((q11EdgeS005G033082P01LogDown - (1 : Rat)) / (q11EdgeS005G033082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G033082P01LogDown = N3.frac (-174571977523) (924939650253) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G033082P01LogY = N3.frac (-174571977523) (924939650253) := by simp only [q11EdgeS005G033082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (924939650253 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (924939650253 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-174571977523 : Int) * 924939650253 = (-174571977523 : Int) * 924939650253 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G033082P01LogDown = q11EdgeS005G033082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G033082P01LogH0 : Rat := ((59526684253865318726653124364756224302276417533756736686364036284942873179954521645422959408524171134321583870408341893156 : Rat) / 58813015352406281603091441310009910792950850252515250795617674282529800590401699418247360251013052070309761987002173477955)
def q11EdgeS005G033082P01LogH1 : Rat := ((23417887182153351865703727355545353673932221029848956608571258978003681209259094204292974098565369 : Rat) / 68745876260126484473092202990442414183699672015222989971273912168154757412682975127659171908921995)
def q11EdgeS005G033082P01LogH2 : Rat := ((16491842672927517975992000011461205039580948478540790906999169068351820576 : Rat) / 80356286350131209620677324115259561913707589419452279886706429845672433555)
def q11EdgeS005G033082P01LogH3 : Rat := ((2760165532074236590687615590810533238654589261837 : Rat) / 18785512985684366283305720920168208008996153370079)
def q11EdgeS005G033082P01LogH4 : Rat := ((358700937064376998057180 : Rat) / 3136882307570520530868033)
def q11EdgeS005G033082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G033082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G033082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G033082P01LogP1 : Rat := ((30475375336290817215529 : Rat) / 855513356610141962964009)
def q11EdgeS005G033082P01LogP2 : Rat := ((928748501887802640490917940238336040838749841 : Rat) / 731903103338351933115807308577982130220629352081)
def q11EdgeS005G033082P01LogP3 : Rat := ((28303959188048586082498336491815170725650470571502252834445011480889 : Rat) / 626152880650373061979303824274749833093825372099628154961348803992252729)
def q11EdgeS005G033082P01LogP4 : Rat := ((862573779758837744867757410683370448301441751660907004728194436600785312012640575777525281 : Rat) / 535682152676310268621497685639811019613244197521218103672264250660946161657269936059681859030561)
def q11EdgeS005G033082P01LogP5 : Rat := ((26287259693393631142786504869262957586022613762647272105137461403113653519473040431497470578802172642398823288649 : Rat) / 458283236512256739764348893324752551633383248720898058147670189214517926678454800661667742215686120028387755742874079049)
def q11EdgeS005G033082P01LogP6 : Rat := ((801114105718719976336277794891867911675684715304105158405066703515505460733239514210244033021285107630908894946314109396975020812230321 : Rat) / 392067429946760332088504299677632412186622422070598347679845350972461026487981397510637157883283896746747439140783838320799288579832252207947441)
theorem q11EdgeS005G033082P01LogH6_exact : hsum (q11EdgeS005G033082P01LogY ^ 2) 6 0 = q11EdgeS005G033082P01LogH6 := by
  have hBridge1 : q11EdgeS005G033082P01LogY = N3.frac (-174571977523) (924939650253) := by simp only [q11EdgeS005G033082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (924939650253 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (924939650253 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (855513356610141962964009 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-174571977523 : Int) * (-174571977523 : Int) * (855513356610141962964009 : Int) = (30475375336290817215529 : Int) * 924939650253 * 924939650253 := by decide +kernel
  have hBridge6 : (q11EdgeS005G033082P01LogY * q11EdgeS005G033082P01LogY) = N3.frac (30475375336290817215529) (855513356610141962964009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P01LogY ^ 2) = (q11EdgeS005G033082P01LogY * q11EdgeS005G033082P01LogY) := pow_two q11EdgeS005G033082P01LogY
  have hBridge8 : (q11EdgeS005G033082P01LogY ^ 2) = N3.frac (30475375336290817215529) (855513356610141962964009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082P01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G033082P01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G033082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G033082P01LogH5_exact : hsum (q11EdgeS005G033082P01LogY ^ 2) 5 1 = q11EdgeS005G033082P01LogH5 := by
  have hBridge1 : q11EdgeS005G033082P01LogY = N3.frac (-174571977523) (924939650253) := by simp only [q11EdgeS005G033082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (924939650253 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (924939650253 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (855513356610141962964009 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-174571977523 : Int) * (-174571977523 : Int) * (855513356610141962964009 : Int) = (30475375336290817215529 : Int) * 924939650253 * 924939650253 := by decide +kernel
  have hBridge6 : (q11EdgeS005G033082P01LogY * q11EdgeS005G033082P01LogY) = N3.frac (30475375336290817215529) (855513356610141962964009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P01LogY ^ 2) = (q11EdgeS005G033082P01LogY * q11EdgeS005G033082P01LogY) := pow_two q11EdgeS005G033082P01LogY
  have hBridge8 : (q11EdgeS005G033082P01LogY ^ 2) = N3.frac (30475375336290817215529) (855513356610141962964009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082P01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G033082P01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G033082P01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G033082P01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (855513356610141962964009 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (30475375336290817215529 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 855513356610141962964009 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G033082P01LogY ^ 2) * q11EdgeS005G033082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G033082P01LogY ^ 2) * q11EdgeS005G033082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G033082P01LogY ^ 2) * q11EdgeS005G033082P01LogH6)) = q11EdgeS005G033082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G033082P01LogY ^ 2) 5 0 q11EdgeS005G033082P01LogH6 q11EdgeS005G033082P01LogH5 q11EdgeS005G033082P01LogH6_exact hBridge32
theorem q11EdgeS005G033082P01LogH4_exact : hsum (q11EdgeS005G033082P01LogY ^ 2) 4 2 = q11EdgeS005G033082P01LogH4 := by
  have hBridge1 : q11EdgeS005G033082P01LogY = N3.frac (-174571977523) (924939650253) := by simp only [q11EdgeS005G033082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (924939650253 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (924939650253 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (855513356610141962964009 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-174571977523 : Int) * (-174571977523 : Int) * (855513356610141962964009 : Int) = (30475375336290817215529 : Int) * 924939650253 * 924939650253 := by decide +kernel
  have hBridge6 : (q11EdgeS005G033082P01LogY * q11EdgeS005G033082P01LogY) = N3.frac (30475375336290817215529) (855513356610141962964009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P01LogY ^ 2) = (q11EdgeS005G033082P01LogY * q11EdgeS005G033082P01LogY) := pow_two q11EdgeS005G033082P01LogY
  have hBridge8 : (q11EdgeS005G033082P01LogY ^ 2) = N3.frac (30475375336290817215529) (855513356610141962964009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082P01LogH4 = N3.frac (358700937064376998057180) (3136882307570520530868033) := by simp only [q11EdgeS005G033082P01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G033082P01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G033082P01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (855513356610141962964009 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9410646922711561592604099 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (30475375336290817215529 : Int) * (1 : Int) * (9410646922711561592604099 : Int) = (30475375336290817215529 : Int) * 855513356610141962964009 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G033082P01LogY ^ 2) * q11EdgeS005G033082P01LogH5) = N3.frac (30475375336290817215529) (9410646922711561592604099) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (9410646922711561592604099 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (3136882307570520530868033 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 9410646922711561592604099 + (30475375336290817215529 : Int) * 9) * (3136882307570520530868033 : Int) = (358700937064376998057180 : Int) * 9 * 9410646922711561592604099 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G033082P01LogY ^ 2) * q11EdgeS005G033082P01LogH5)) = N3.frac (358700937064376998057180) (3136882307570520530868033) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3136882307570520530868033 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3136882307570520530868033 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (358700937064376998057180 : Int) * 3136882307570520530868033 = (358700937064376998057180 : Int) * 3136882307570520530868033 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G033082P01LogY ^ 2) * q11EdgeS005G033082P01LogH5)) = q11EdgeS005G033082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G033082P01LogY ^ 2) 4 1 q11EdgeS005G033082P01LogH5 q11EdgeS005G033082P01LogH4 q11EdgeS005G033082P01LogH5_exact hBridge32
theorem q11EdgeS005G033082P01LogH3_exact : hsum (q11EdgeS005G033082P01LogY ^ 2) 3 3 = q11EdgeS005G033082P01LogH3 := by
  have hBridge1 : q11EdgeS005G033082P01LogY = N3.frac (-174571977523) (924939650253) := by simp only [q11EdgeS005G033082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (924939650253 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (924939650253 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (855513356610141962964009 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-174571977523 : Int) * (-174571977523 : Int) * (855513356610141962964009 : Int) = (30475375336290817215529 : Int) * 924939650253 * 924939650253 := by decide +kernel
  have hBridge6 : (q11EdgeS005G033082P01LogY * q11EdgeS005G033082P01LogY) = N3.frac (30475375336290817215529) (855513356610141962964009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P01LogY ^ 2) = (q11EdgeS005G033082P01LogY * q11EdgeS005G033082P01LogY) := pow_two q11EdgeS005G033082P01LogY
  have hBridge8 : (q11EdgeS005G033082P01LogY ^ 2) = N3.frac (30475375336290817215529) (855513356610141962964009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082P01LogH3 = N3.frac (2760165532074236590687615590810533238654589261837) (18785512985684366283305720920168208008996153370079) := by simp only [q11EdgeS005G033082P01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G033082P01LogH4 = N3.frac (358700937064376998057180) (3136882307570520530868033) := by simp only [q11EdgeS005G033082P01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (855513356610141962964009 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3136882307570520530868033 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2683644712240623754757960131452601144142307624297 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (30475375336290817215529 : Int) * (358700937064376998057180 : Int) * (2683644712240623754757960131452601144142307624297 : Int) = (10931545690516119418522208479704584930325948220 : Int) * 855513356610141962964009 * 3136882307570520530868033 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G033082P01LogY ^ 2) * q11EdgeS005G033082P01LogH4) = N3.frac (10931545690516119418522208479704584930325948220) (2683644712240623754757960131452601144142307624297) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2683644712240623754757960131452601144142307624297 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (18785512985684366283305720920168208008996153370079 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2683644712240623754757960131452601144142307624297 + (10931545690516119418522208479704584930325948220 : Int) * 7) * (18785512985684366283305720920168208008996153370079 : Int) = (2760165532074236590687615590810533238654589261837 : Int) * 7 * 2683644712240623754757960131452601144142307624297 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G033082P01LogY ^ 2) * q11EdgeS005G033082P01LogH4)) = N3.frac (2760165532074236590687615590810533238654589261837) (18785512985684366283305720920168208008996153370079) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18785512985684366283305720920168208008996153370079 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (18785512985684366283305720920168208008996153370079 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2760165532074236590687615590810533238654589261837 : Int) * 18785512985684366283305720920168208008996153370079 = (2760165532074236590687615590810533238654589261837 : Int) * 18785512985684366283305720920168208008996153370079 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G033082P01LogY ^ 2) * q11EdgeS005G033082P01LogH4)) = q11EdgeS005G033082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G033082P01LogY ^ 2) 3 2 q11EdgeS005G033082P01LogH4 q11EdgeS005G033082P01LogH3 q11EdgeS005G033082P01LogH4_exact hBridge32
theorem q11EdgeS005G033082P01LogH2_exact : hsum (q11EdgeS005G033082P01LogY ^ 2) 2 4 = q11EdgeS005G033082P01LogH2 := by
  have hBridge1 : q11EdgeS005G033082P01LogY = N3.frac (-174571977523) (924939650253) := by simp only [q11EdgeS005G033082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (924939650253 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (924939650253 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (855513356610141962964009 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-174571977523 : Int) * (-174571977523 : Int) * (855513356610141962964009 : Int) = (30475375336290817215529 : Int) * 924939650253 * 924939650253 := by decide +kernel
  have hBridge6 : (q11EdgeS005G033082P01LogY * q11EdgeS005G033082P01LogY) = N3.frac (30475375336290817215529) (855513356610141962964009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P01LogY ^ 2) = (q11EdgeS005G033082P01LogY * q11EdgeS005G033082P01LogY) := pow_two q11EdgeS005G033082P01LogY
  have hBridge8 : (q11EdgeS005G033082P01LogY ^ 2) = N3.frac (30475375336290817215529) (855513356610141962964009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082P01LogH2 = N3.frac (16491842672927517975992000011461205039580948478540790906999169068351820576) (80356286350131209620677324115259561913707589419452279886706429845672433555) := by simp only [q11EdgeS005G033082P01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G033082P01LogH3 = N3.frac (2760165532074236590687615590810533238654589261837) (18785512985684366283305720920168208008996153370079) := by simp only [q11EdgeS005G033082P01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (855513356610141962964009 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (18785512985684366283305720920168208008996153370079 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (16071257270026241924135464823051912382741517883890455977341285969134486711 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (30475375336290817215529 : Int) * (2760165532074236590687615590810533238654589261837 : Int) * (16071257270026241924135464823051912382741517883890455977341285969134486711 : Int) = (84117080580255210371307037681858531367886118930066985931576619843466773 : Int) * 855513356610141962964009 * 18785512985684366283305720920168208008996153370079 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G033082P01LogY ^ 2) * q11EdgeS005G033082P01LogH3) = N3.frac (84117080580255210371307037681858531367886118930066985931576619843466773) (16071257270026241924135464823051912382741517883890455977341285969134486711) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (16071257270026241924135464823051912382741517883890455977341285969134486711 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (80356286350131209620677324115259561913707589419452279886706429845672433555 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 16071257270026241924135464823051912382741517883890455977341285969134486711 + (84117080580255210371307037681858531367886118930066985931576619843466773 : Int) * 5) * (80356286350131209620677324115259561913707589419452279886706429845672433555 : Int) = (16491842672927517975992000011461205039580948478540790906999169068351820576 : Int) * 5 * 16071257270026241924135464823051912382741517883890455977341285969134486711 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G033082P01LogY ^ 2) * q11EdgeS005G033082P01LogH3)) = N3.frac (16491842672927517975992000011461205039580948478540790906999169068351820576) (80356286350131209620677324115259561913707589419452279886706429845672433555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (80356286350131209620677324115259561913707589419452279886706429845672433555 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (80356286350131209620677324115259561913707589419452279886706429845672433555 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (16491842672927517975992000011461205039580948478540790906999169068351820576 : Int) * 80356286350131209620677324115259561913707589419452279886706429845672433555 = (16491842672927517975992000011461205039580948478540790906999169068351820576 : Int) * 80356286350131209620677324115259561913707589419452279886706429845672433555 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G033082P01LogY ^ 2) * q11EdgeS005G033082P01LogH3)) = q11EdgeS005G033082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G033082P01LogY ^ 2) 2 3 q11EdgeS005G033082P01LogH3 q11EdgeS005G033082P01LogH2 q11EdgeS005G033082P01LogH3_exact hBridge32
theorem q11EdgeS005G033082P01LogH1_exact : hsum (q11EdgeS005G033082P01LogY ^ 2) 1 5 = q11EdgeS005G033082P01LogH1 := by
  have hBridge1 : q11EdgeS005G033082P01LogY = N3.frac (-174571977523) (924939650253) := by simp only [q11EdgeS005G033082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (924939650253 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (924939650253 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (855513356610141962964009 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-174571977523 : Int) * (-174571977523 : Int) * (855513356610141962964009 : Int) = (30475375336290817215529 : Int) * 924939650253 * 924939650253 := by decide +kernel
  have hBridge6 : (q11EdgeS005G033082P01LogY * q11EdgeS005G033082P01LogY) = N3.frac (30475375336290817215529) (855513356610141962964009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P01LogY ^ 2) = (q11EdgeS005G033082P01LogY * q11EdgeS005G033082P01LogY) := pow_two q11EdgeS005G033082P01LogY
  have hBridge8 : (q11EdgeS005G033082P01LogY ^ 2) = N3.frac (30475375336290817215529) (855513356610141962964009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082P01LogH1 = N3.frac (23417887182153351865703727355545353673932221029848956608571258978003681209259094204292974098565369) (68745876260126484473092202990442414183699672015222989971273912168154757412682975127659171908921995) := by simp only [q11EdgeS005G033082P01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G033082P01LogH2 = N3.frac (16491842672927517975992000011461205039580948478540790906999169068351820576) (80356286350131209620677324115259561913707589419452279886706429845672433555) := by simp only [q11EdgeS005G033082P01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (855513356610141962964009 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (80356286350131209620677324115259561913707589419452279886706429845672433555 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (68745876260126484473092202990442414183699672015222989971273912168154757412682975127659171908921995 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (30475375336290817215529 : Int) * (16491842672927517975992000011461205039580948478540790906999169068351820576 : Int) * (68745876260126484473092202990442414183699672015222989971273912168154757412682975127659171908921995 : Int) = (502595095444523708006326358731215612698997024774626618146621588618762071698102495073250128924704 : Int) * 855513356610141962964009 * 80356286350131209620677324115259561913707589419452279886706429845672433555 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G033082P01LogY ^ 2) * q11EdgeS005G033082P01LogH2) = N3.frac (502595095444523708006326358731215612698997024774626618146621588618762071698102495073250128924704) (68745876260126484473092202990442414183699672015222989971273912168154757412682975127659171908921995) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (68745876260126484473092202990442414183699672015222989971273912168154757412682975127659171908921995 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (68745876260126484473092202990442414183699672015222989971273912168154757412682975127659171908921995 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 68745876260126484473092202990442414183699672015222989971273912168154757412682975127659171908921995 + (502595095444523708006326358731215612698997024774626618146621588618762071698102495073250128924704 : Int) * 3) * (68745876260126484473092202990442414183699672015222989971273912168154757412682975127659171908921995 : Int) = (23417887182153351865703727355545353673932221029848956608571258978003681209259094204292974098565369 : Int) * 3 * 68745876260126484473092202990442414183699672015222989971273912168154757412682975127659171908921995 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G033082P01LogY ^ 2) * q11EdgeS005G033082P01LogH2)) = N3.frac (23417887182153351865703727355545353673932221029848956608571258978003681209259094204292974098565369) (68745876260126484473092202990442414183699672015222989971273912168154757412682975127659171908921995) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (68745876260126484473092202990442414183699672015222989971273912168154757412682975127659171908921995 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (68745876260126484473092202990442414183699672015222989971273912168154757412682975127659171908921995 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (23417887182153351865703727355545353673932221029848956608571258978003681209259094204292974098565369 : Int) * 68745876260126484473092202990442414183699672015222989971273912168154757412682975127659171908921995 = (23417887182153351865703727355545353673932221029848956608571258978003681209259094204292974098565369 : Int) * 68745876260126484473092202990442414183699672015222989971273912168154757412682975127659171908921995 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G033082P01LogY ^ 2) * q11EdgeS005G033082P01LogH2)) = q11EdgeS005G033082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G033082P01LogY ^ 2) 1 4 q11EdgeS005G033082P01LogH2 q11EdgeS005G033082P01LogH1 q11EdgeS005G033082P01LogH2_exact hBridge32
theorem q11EdgeS005G033082P01LogH0_exact : hsum (q11EdgeS005G033082P01LogY ^ 2) 0 6 = q11EdgeS005G033082P01LogH0 := by
  have hBridge1 : q11EdgeS005G033082P01LogY = N3.frac (-174571977523) (924939650253) := by simp only [q11EdgeS005G033082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (924939650253 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (924939650253 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (855513356610141962964009 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-174571977523 : Int) * (-174571977523 : Int) * (855513356610141962964009 : Int) = (30475375336290817215529 : Int) * 924939650253 * 924939650253 := by decide +kernel
  have hBridge6 : (q11EdgeS005G033082P01LogY * q11EdgeS005G033082P01LogY) = N3.frac (30475375336290817215529) (855513356610141962964009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P01LogY ^ 2) = (q11EdgeS005G033082P01LogY * q11EdgeS005G033082P01LogY) := pow_two q11EdgeS005G033082P01LogY
  have hBridge8 : (q11EdgeS005G033082P01LogY ^ 2) = N3.frac (30475375336290817215529) (855513356610141962964009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082P01LogH0 = N3.frac (59526684253865318726653124364756224302276417533756736686364036284942873179954521645422959408524171134321583870408341893156) (58813015352406281603091441310009910792950850252515250795617674282529800590401699418247360251013052070309761987002173477955) := by simp only [q11EdgeS005G033082P01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G033082P01LogH1 = N3.frac (23417887182153351865703727355545353673932221029848956608571258978003681209259094204292974098565369) (68745876260126484473092202990442414183699672015222989971273912168154757412682975127659171908921995) := by simp only [q11EdgeS005G033082P01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (855513356610141962964009 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (68745876260126484473092202990442414183699672015222989971273912168154757412682975127659171908921995 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (58813015352406281603091441310009910792950850252515250795617674282529800590401699418247360251013052070309761987002173477955 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (30475375336290817215529 : Int) * (23417887182153351865703727355545353673932221029848956608571258978003681209259094204292974098565369 : Int) * (58813015352406281603091441310009910792950850252515250795617674282529800590401699418247360251013052070309761987002173477955 : Int) = (713668901459037123561683054746313509325567281241485890746362002413072589552822227175599157511119064011821883406168415201 : Int) * 855513356610141962964009 * 68745876260126484473092202990442414183699672015222989971273912168154757412682975127659171908921995 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G033082P01LogY ^ 2) * q11EdgeS005G033082P01LogH1) = N3.frac (713668901459037123561683054746313509325567281241485890746362002413072589552822227175599157511119064011821883406168415201) (58813015352406281603091441310009910792950850252515250795617674282529800590401699418247360251013052070309761987002173477955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (58813015352406281603091441310009910792950850252515250795617674282529800590401699418247360251013052070309761987002173477955 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (58813015352406281603091441310009910792950850252515250795617674282529800590401699418247360251013052070309761987002173477955 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 58813015352406281603091441310009910792950850252515250795617674282529800590401699418247360251013052070309761987002173477955 + (713668901459037123561683054746313509325567281241485890746362002413072589552822227175599157511119064011821883406168415201 : Int) * 1) * (58813015352406281603091441310009910792950850252515250795617674282529800590401699418247360251013052070309761987002173477955 : Int) = (59526684253865318726653124364756224302276417533756736686364036284942873179954521645422959408524171134321583870408341893156 : Int) * 1 * 58813015352406281603091441310009910792950850252515250795617674282529800590401699418247360251013052070309761987002173477955 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G033082P01LogY ^ 2) * q11EdgeS005G033082P01LogH1)) = N3.frac (59526684253865318726653124364756224302276417533756736686364036284942873179954521645422959408524171134321583870408341893156) (58813015352406281603091441310009910792950850252515250795617674282529800590401699418247360251013052070309761987002173477955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (58813015352406281603091441310009910792950850252515250795617674282529800590401699418247360251013052070309761987002173477955 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (58813015352406281603091441310009910792950850252515250795617674282529800590401699418247360251013052070309761987002173477955 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (59526684253865318726653124364756224302276417533756736686364036284942873179954521645422959408524171134321583870408341893156 : Int) * 58813015352406281603091441310009910792950850252515250795617674282529800590401699418247360251013052070309761987002173477955 = (59526684253865318726653124364756224302276417533756736686364036284942873179954521645422959408524171134321583870408341893156 : Int) * 58813015352406281603091441310009910792950850252515250795617674282529800590401699418247360251013052070309761987002173477955 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G033082P01LogY ^ 2) * q11EdgeS005G033082P01LogH1)) = q11EdgeS005G033082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G033082P01LogY ^ 2) 0 5 q11EdgeS005G033082P01LogH1 q11EdgeS005G033082P01LogH0 q11EdgeS005G033082P01LogH1_exact hBridge32
theorem q11EdgeS005G033082P01LogP0_exact : (q11EdgeS005G033082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G033082P01LogP0 := by
  have hBridge1 : q11EdgeS005G033082P01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G033082P01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G033082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G033082P01LogP1_exact : (q11EdgeS005G033082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G033082P01LogP1 := by
  have hBridge1 : q11EdgeS005G033082P01LogP1 = N3.frac (30475375336290817215529) (855513356610141962964009) := by simp only [q11EdgeS005G033082P01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G033082P01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G033082P01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G033082P01LogY = N3.frac (-174571977523) (924939650253) := by simp only [q11EdgeS005G033082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (924939650253 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (924939650253 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (855513356610141962964009 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-174571977523 : Int) * (-174571977523 : Int) * (855513356610141962964009 : Int) = (30475375336290817215529 : Int) * 924939650253 * 924939650253 := by decide +kernel
  have hBridge8 : (q11EdgeS005G033082P01LogY * q11EdgeS005G033082P01LogY) = N3.frac (30475375336290817215529) (855513356610141962964009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082P01LogY ^ 2) = (q11EdgeS005G033082P01LogY * q11EdgeS005G033082P01LogY) := pow_two q11EdgeS005G033082P01LogY
  have hBridge10 : (q11EdgeS005G033082P01LogY ^ 2) = N3.frac (30475375336290817215529) (855513356610141962964009) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (855513356610141962964009 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (855513356610141962964009 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (30475375336290817215529 : Int) * (855513356610141962964009 : Int) = (30475375336290817215529 : Int) * 1 * 855513356610141962964009 := by decide +kernel
  have hBridge15 : (q11EdgeS005G033082P01LogP0 * (q11EdgeS005G033082P01LogY ^ 2)) = N3.frac (30475375336290817215529) (855513356610141962964009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (855513356610141962964009 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (855513356610141962964009 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (30475375336290817215529 : Int) * 855513356610141962964009 = (30475375336290817215529 : Int) * 855513356610141962964009 := by decide +kernel
  have hBridge19 : (q11EdgeS005G033082P01LogP0 * (q11EdgeS005G033082P01LogY ^ 2)) = q11EdgeS005G033082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082P01LogY ^ 2) 0 q11EdgeS005G033082P01LogP0 q11EdgeS005G033082P01LogP1 q11EdgeS005G033082P01LogP0_exact hBridge19
theorem q11EdgeS005G033082P01LogP2_exact : (q11EdgeS005G033082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G033082P01LogP2 := by
  have hBridge1 : q11EdgeS005G033082P01LogP2 = N3.frac (928748501887802640490917940238336040838749841) (731903103338351933115807308577982130220629352081) := by simp only [q11EdgeS005G033082P01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G033082P01LogP1 = N3.frac (30475375336290817215529) (855513356610141962964009) := by simp only [q11EdgeS005G033082P01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G033082P01LogY = N3.frac (-174571977523) (924939650253) := by simp only [q11EdgeS005G033082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (924939650253 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (924939650253 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (855513356610141962964009 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-174571977523 : Int) * (-174571977523 : Int) * (855513356610141962964009 : Int) = (30475375336290817215529 : Int) * 924939650253 * 924939650253 := by decide +kernel
  have hBridge8 : (q11EdgeS005G033082P01LogY * q11EdgeS005G033082P01LogY) = N3.frac (30475375336290817215529) (855513356610141962964009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082P01LogY ^ 2) = (q11EdgeS005G033082P01LogY * q11EdgeS005G033082P01LogY) := pow_two q11EdgeS005G033082P01LogY
  have hBridge10 : (q11EdgeS005G033082P01LogY ^ 2) = N3.frac (30475375336290817215529) (855513356610141962964009) := hBridge9.trans hBridge8
  have hInt11 : (855513356610141962964009 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (855513356610141962964009 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (731903103338351933115807308577982130220629352081 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (30475375336290817215529 : Int) * (30475375336290817215529 : Int) * (731903103338351933115807308577982130220629352081 : Int) = (928748501887802640490917940238336040838749841 : Int) * 855513356610141962964009 * 855513356610141962964009 := by decide +kernel
  have hBridge15 : (q11EdgeS005G033082P01LogP1 * (q11EdgeS005G033082P01LogY ^ 2)) = N3.frac (928748501887802640490917940238336040838749841) (731903103338351933115807308577982130220629352081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (731903103338351933115807308577982130220629352081 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (731903103338351933115807308577982130220629352081 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (928748501887802640490917940238336040838749841 : Int) * 731903103338351933115807308577982130220629352081 = (928748501887802640490917940238336040838749841 : Int) * 731903103338351933115807308577982130220629352081 := by decide +kernel
  have hBridge19 : (q11EdgeS005G033082P01LogP1 * (q11EdgeS005G033082P01LogY ^ 2)) = q11EdgeS005G033082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082P01LogY ^ 2) 1 q11EdgeS005G033082P01LogP1 q11EdgeS005G033082P01LogP2 q11EdgeS005G033082P01LogP1_exact hBridge19
theorem q11EdgeS005G033082P01LogP3_exact : (q11EdgeS005G033082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G033082P01LogP3 := by
  have hBridge1 : q11EdgeS005G033082P01LogP3 = N3.frac (28303959188048586082498336491815170725650470571502252834445011480889) (626152880650373061979303824274749833093825372099628154961348803992252729) := by simp only [q11EdgeS005G033082P01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G033082P01LogP2 = N3.frac (928748501887802640490917940238336040838749841) (731903103338351933115807308577982130220629352081) := by simp only [q11EdgeS005G033082P01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G033082P01LogY = N3.frac (-174571977523) (924939650253) := by simp only [q11EdgeS005G033082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (924939650253 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (924939650253 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (855513356610141962964009 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-174571977523 : Int) * (-174571977523 : Int) * (855513356610141962964009 : Int) = (30475375336290817215529 : Int) * 924939650253 * 924939650253 := by decide +kernel
  have hBridge8 : (q11EdgeS005G033082P01LogY * q11EdgeS005G033082P01LogY) = N3.frac (30475375336290817215529) (855513356610141962964009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082P01LogY ^ 2) = (q11EdgeS005G033082P01LogY * q11EdgeS005G033082P01LogY) := pow_two q11EdgeS005G033082P01LogY
  have hBridge10 : (q11EdgeS005G033082P01LogY ^ 2) = N3.frac (30475375336290817215529) (855513356610141962964009) := hBridge9.trans hBridge8
  have hInt11 : (731903103338351933115807308577982130220629352081 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (855513356610141962964009 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (626152880650373061979303824274749833093825372099628154961348803992252729 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (928748501887802640490917940238336040838749841 : Int) * (30475375336290817215529 : Int) * (626152880650373061979303824274749833093825372099628154961348803992252729 : Int) = (28303959188048586082498336491815170725650470571502252834445011480889 : Int) * 731903103338351933115807308577982130220629352081 * 855513356610141962964009 := by decide +kernel
  have hBridge15 : (q11EdgeS005G033082P01LogP2 * (q11EdgeS005G033082P01LogY ^ 2)) = N3.frac (28303959188048586082498336491815170725650470571502252834445011480889) (626152880650373061979303824274749833093825372099628154961348803992252729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (626152880650373061979303824274749833093825372099628154961348803992252729 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (626152880650373061979303824274749833093825372099628154961348803992252729 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (28303959188048586082498336491815170725650470571502252834445011480889 : Int) * 626152880650373061979303824274749833093825372099628154961348803992252729 = (28303959188048586082498336491815170725650470571502252834445011480889 : Int) * 626152880650373061979303824274749833093825372099628154961348803992252729 := by decide +kernel
  have hBridge19 : (q11EdgeS005G033082P01LogP2 * (q11EdgeS005G033082P01LogY ^ 2)) = q11EdgeS005G033082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082P01LogY ^ 2) 2 q11EdgeS005G033082P01LogP2 q11EdgeS005G033082P01LogP3 q11EdgeS005G033082P01LogP2_exact hBridge19
theorem q11EdgeS005G033082P01LogP4_exact : (q11EdgeS005G033082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G033082P01LogP4 := by
  have hBridge1 : q11EdgeS005G033082P01LogP4 = N3.frac (862573779758837744867757410683370448301441751660907004728194436600785312012640575777525281) (535682152676310268621497685639811019613244197521218103672264250660946161657269936059681859030561) := by simp only [q11EdgeS005G033082P01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G033082P01LogP3 = N3.frac (28303959188048586082498336491815170725650470571502252834445011480889) (626152880650373061979303824274749833093825372099628154961348803992252729) := by simp only [q11EdgeS005G033082P01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G033082P01LogY = N3.frac (-174571977523) (924939650253) := by simp only [q11EdgeS005G033082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (924939650253 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (924939650253 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (855513356610141962964009 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-174571977523 : Int) * (-174571977523 : Int) * (855513356610141962964009 : Int) = (30475375336290817215529 : Int) * 924939650253 * 924939650253 := by decide +kernel
  have hBridge8 : (q11EdgeS005G033082P01LogY * q11EdgeS005G033082P01LogY) = N3.frac (30475375336290817215529) (855513356610141962964009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082P01LogY ^ 2) = (q11EdgeS005G033082P01LogY * q11EdgeS005G033082P01LogY) := pow_two q11EdgeS005G033082P01LogY
  have hBridge10 : (q11EdgeS005G033082P01LogY ^ 2) = N3.frac (30475375336290817215529) (855513356610141962964009) := hBridge9.trans hBridge8
  have hInt11 : (626152880650373061979303824274749833093825372099628154961348803992252729 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (855513356610141962964009 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (535682152676310268621497685639811019613244197521218103672264250660946161657269936059681859030561 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (28303959188048586082498336491815170725650470571502252834445011480889 : Int) * (30475375336290817215529 : Int) * (535682152676310268621497685639811019613244197521218103672264250660946161657269936059681859030561 : Int) = (862573779758837744867757410683370448301441751660907004728194436600785312012640575777525281 : Int) * 626152880650373061979303824274749833093825372099628154961348803992252729 * 855513356610141962964009 := by decide +kernel
  have hBridge15 : (q11EdgeS005G033082P01LogP3 * (q11EdgeS005G033082P01LogY ^ 2)) = N3.frac (862573779758837744867757410683370448301441751660907004728194436600785312012640575777525281) (535682152676310268621497685639811019613244197521218103672264250660946161657269936059681859030561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (535682152676310268621497685639811019613244197521218103672264250660946161657269936059681859030561 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (535682152676310268621497685639811019613244197521218103672264250660946161657269936059681859030561 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (862573779758837744867757410683370448301441751660907004728194436600785312012640575777525281 : Int) * 535682152676310268621497685639811019613244197521218103672264250660946161657269936059681859030561 = (862573779758837744867757410683370448301441751660907004728194436600785312012640575777525281 : Int) * 535682152676310268621497685639811019613244197521218103672264250660946161657269936059681859030561 := by decide +kernel
  have hBridge19 : (q11EdgeS005G033082P01LogP3 * (q11EdgeS005G033082P01LogY ^ 2)) = q11EdgeS005G033082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082P01LogY ^ 2) 3 q11EdgeS005G033082P01LogP3 q11EdgeS005G033082P01LogP4 q11EdgeS005G033082P01LogP3_exact hBridge19
theorem q11EdgeS005G033082P01LogP5_exact : (q11EdgeS005G033082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G033082P01LogP5 := by
  have hBridge1 : q11EdgeS005G033082P01LogP5 = N3.frac (26287259693393631142786504869262957586022613762647272105137461403113653519473040431497470578802172642398823288649) (458283236512256739764348893324752551633383248720898058147670189214517926678454800661667742215686120028387755742874079049) := by simp only [q11EdgeS005G033082P01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G033082P01LogP4 = N3.frac (862573779758837744867757410683370448301441751660907004728194436600785312012640575777525281) (535682152676310268621497685639811019613244197521218103672264250660946161657269936059681859030561) := by simp only [q11EdgeS005G033082P01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G033082P01LogY = N3.frac (-174571977523) (924939650253) := by simp only [q11EdgeS005G033082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (924939650253 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (924939650253 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (855513356610141962964009 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-174571977523 : Int) * (-174571977523 : Int) * (855513356610141962964009 : Int) = (30475375336290817215529 : Int) * 924939650253 * 924939650253 := by decide +kernel
  have hBridge8 : (q11EdgeS005G033082P01LogY * q11EdgeS005G033082P01LogY) = N3.frac (30475375336290817215529) (855513356610141962964009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082P01LogY ^ 2) = (q11EdgeS005G033082P01LogY * q11EdgeS005G033082P01LogY) := pow_two q11EdgeS005G033082P01LogY
  have hBridge10 : (q11EdgeS005G033082P01LogY ^ 2) = N3.frac (30475375336290817215529) (855513356610141962964009) := hBridge9.trans hBridge8
  have hInt11 : (535682152676310268621497685639811019613244197521218103672264250660946161657269936059681859030561 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (855513356610141962964009 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (458283236512256739764348893324752551633383248720898058147670189214517926678454800661667742215686120028387755742874079049 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (862573779758837744867757410683370448301441751660907004728194436600785312012640575777525281 : Int) * (30475375336290817215529 : Int) * (458283236512256739764348893324752551633383248720898058147670189214517926678454800661667742215686120028387755742874079049 : Int) = (26287259693393631142786504869262957586022613762647272105137461403113653519473040431497470578802172642398823288649 : Int) * 535682152676310268621497685639811019613244197521218103672264250660946161657269936059681859030561 * 855513356610141962964009 := by decide +kernel
  have hBridge15 : (q11EdgeS005G033082P01LogP4 * (q11EdgeS005G033082P01LogY ^ 2)) = N3.frac (26287259693393631142786504869262957586022613762647272105137461403113653519473040431497470578802172642398823288649) (458283236512256739764348893324752551633383248720898058147670189214517926678454800661667742215686120028387755742874079049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (458283236512256739764348893324752551633383248720898058147670189214517926678454800661667742215686120028387755742874079049 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (458283236512256739764348893324752551633383248720898058147670189214517926678454800661667742215686120028387755742874079049 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (26287259693393631142786504869262957586022613762647272105137461403113653519473040431497470578802172642398823288649 : Int) * 458283236512256739764348893324752551633383248720898058147670189214517926678454800661667742215686120028387755742874079049 = (26287259693393631142786504869262957586022613762647272105137461403113653519473040431497470578802172642398823288649 : Int) * 458283236512256739764348893324752551633383248720898058147670189214517926678454800661667742215686120028387755742874079049 := by decide +kernel
  have hBridge19 : (q11EdgeS005G033082P01LogP4 * (q11EdgeS005G033082P01LogY ^ 2)) = q11EdgeS005G033082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082P01LogY ^ 2) 4 q11EdgeS005G033082P01LogP4 q11EdgeS005G033082P01LogP5 q11EdgeS005G033082P01LogP4_exact hBridge19
theorem q11EdgeS005G033082P01LogP6_exact : (q11EdgeS005G033082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G033082P01LogP6 := by
  have hBridge1 : q11EdgeS005G033082P01LogP6 = N3.frac (801114105718719976336277794891867911675684715304105158405066703515505460733239514210244033021285107630908894946314109396975020812230321) (392067429946760332088504299677632412186622422070598347679845350972461026487981397510637157883283896746747439140783838320799288579832252207947441) := by simp only [q11EdgeS005G033082P01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G033082P01LogP5 = N3.frac (26287259693393631142786504869262957586022613762647272105137461403113653519473040431497470578802172642398823288649) (458283236512256739764348893324752551633383248720898058147670189214517926678454800661667742215686120028387755742874079049) := by simp only [q11EdgeS005G033082P01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G033082P01LogY = N3.frac (-174571977523) (924939650253) := by simp only [q11EdgeS005G033082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (924939650253 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (924939650253 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (855513356610141962964009 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-174571977523 : Int) * (-174571977523 : Int) * (855513356610141962964009 : Int) = (30475375336290817215529 : Int) * 924939650253 * 924939650253 := by decide +kernel
  have hBridge8 : (q11EdgeS005G033082P01LogY * q11EdgeS005G033082P01LogY) = N3.frac (30475375336290817215529) (855513356610141962964009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082P01LogY ^ 2) = (q11EdgeS005G033082P01LogY * q11EdgeS005G033082P01LogY) := pow_two q11EdgeS005G033082P01LogY
  have hBridge10 : (q11EdgeS005G033082P01LogY ^ 2) = N3.frac (30475375336290817215529) (855513356610141962964009) := hBridge9.trans hBridge8
  have hInt11 : (458283236512256739764348893324752551633383248720898058147670189214517926678454800661667742215686120028387755742874079049 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (855513356610141962964009 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (392067429946760332088504299677632412186622422070598347679845350972461026487981397510637157883283896746747439140783838320799288579832252207947441 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (26287259693393631142786504869262957586022613762647272105137461403113653519473040431497470578802172642398823288649 : Int) * (30475375336290817215529 : Int) * (392067429946760332088504299677632412186622422070598347679845350972461026487981397510637157883283896746747439140783838320799288579832252207947441 : Int) = (801114105718719976336277794891867911675684715304105158405066703515505460733239514210244033021285107630908894946314109396975020812230321 : Int) * 458283236512256739764348893324752551633383248720898058147670189214517926678454800661667742215686120028387755742874079049 * 855513356610141962964009 := by decide +kernel
  have hBridge15 : (q11EdgeS005G033082P01LogP5 * (q11EdgeS005G033082P01LogY ^ 2)) = N3.frac (801114105718719976336277794891867911675684715304105158405066703515505460733239514210244033021285107630908894946314109396975020812230321) (392067429946760332088504299677632412186622422070598347679845350972461026487981397510637157883283896746747439140783838320799288579832252207947441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (392067429946760332088504299677632412186622422070598347679845350972461026487981397510637157883283896746747439140783838320799288579832252207947441 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (392067429946760332088504299677632412186622422070598347679845350972461026487981397510637157883283896746747439140783838320799288579832252207947441 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (801114105718719976336277794891867911675684715304105158405066703515505460733239514210244033021285107630908894946314109396975020812230321 : Int) * 392067429946760332088504299677632412186622422070598347679845350972461026487981397510637157883283896746747439140783838320799288579832252207947441 = (801114105718719976336277794891867911675684715304105158405066703515505460733239514210244033021285107630908894946314109396975020812230321 : Int) * 392067429946760332088504299677632412186622422070598347679845350972461026487981397510637157883283896746747439140783838320799288579832252207947441 := by decide +kernel
  have hBridge19 : (q11EdgeS005G033082P01LogP5 * (q11EdgeS005G033082P01LogY ^ 2)) = q11EdgeS005G033082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082P01LogY ^ 2) 5 q11EdgeS005G033082P01LogP5 q11EdgeS005G033082P01LogP6 q11EdgeS005G033082P01LogP5_exact hBridge19
def q11EdgeS005G033082P01LogPositive : QI := ⟨((-1182200674661 : Rat) / 1099511627776), ((-295550168225 : Rat) / 274877906944)⟩
theorem q11EdgeS005G033082P01LogPositive_exact : logPos q11EdgeS005G033082P01LogArgument q11EdgeS005G033082P01LogK = q11EdgeS005G033082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G033082P01LogArgument q11EdgeS005G033082P01LogK q11EdgeS005G033082P01LogDown q11EdgeS005G033082P01LogUp q11EdgeS005G033082P01LogY q11EdgeS005G033082P01LogH0 q11EdgeS005G033082P01LogP6 q11EdgeS005G033082P01LogPositive
    q11EdgeS005G033082P01LogDown_exact q11EdgeS005G033082P01LogUp_exact q11EdgeS005G033082P01LogY_exact q11EdgeS005G033082P01LogH0_exact q11EdgeS005G033082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G033082P01LogDown = N3.frac (375183836365) (549755813888) := by simp only [q11EdgeS005G033082P01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G033082P01LogUp = N3.frac (750367672731) (1099511627776) := by simp only [q11EdgeS005G033082P01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G033082P01LogY = N3.frac (-174571977523) (924939650253) := by simp only [q11EdgeS005G033082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G033082P01LogH0 = N3.frac (59526684253865318726653124364756224302276417533756736686364036284942873179954521645422959408524171134321583870408341893156) (58813015352406281603091441310009910792950850252515250795617674282529800590401699418247360251013052070309761987002173477955) := by simp only [q11EdgeS005G033082P01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G033082P01LogP6 = N3.frac (801114105718719976336277794891867911675684715304105158405066703515505460733239514210244033021285107630908894946314109396975020812230321) (392067429946760332088504299677632412186622422070598347679845350972461026487981397510637157883283896746747439140783838320799288579832252207947441) := by simp only [q11EdgeS005G033082P01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (375183836365 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G033082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (924939650253 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-174571977523 : Int) * 1 < (0 : Int) * 924939650253 := by decide +kernel
  have hBridge16 : q11EdgeS005G033082P01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G033082P01LogY) = N3.frac (174571977523) (924939650253) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-174571977523) (924939650253))
  have hInt18 : (924939650253 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (58813015352406281603091441310009910792950850252515250795617674282529800590401699418247360251013052070309761987002173477955 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (54398489850378985647923625888858243036795689330380432804447191635988386466135980768690546956812506670850388817629464668650530305672615 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-174571977523 : Int) * (59526684253865318726653124364756224302276417533756736686364036284942873179954521645422959408524171134321583870408341893156 : Int) * (54398489850378985647923625888858243036795689330380432804447191635988386466135980768690546956812506670850388817629464668650530305672615 : Int) = (-10391690985584494446618520207621947242271345119435944130561772042930603680110060286846993845693022977862992953278684405803728499532588 : Int) * 924939650253 * 58813015352406281603091441310009910792950850252515250795617674282529800590401699418247360251013052070309761987002173477955 := by decide +kernel
  have hBridge22 : (q11EdgeS005G033082P01LogY * q11EdgeS005G033082P01LogH0) = N3.frac (-10391690985584494446618520207621947242271345119435944130561772042930603680110060286846993845693022977862992953278684405803728499532588) (54398489850378985647923625888858243036795689330380432804447191635988386466135980768690546956812506670850388817629464668650530305672615) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (54398489850378985647923625888858243036795689330380432804447191635988386466135980768690546956812506670850388817629464668650530305672615 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (54398489850378985647923625888858243036795689330380432804447191635988386466135980768690546956812506670850388817629464668650530305672615 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-10391690985584494446618520207621947242271345119435944130561772042930603680110060286846993845693022977862992953278684405803728499532588 : Int) * (54398489850378985647923625888858243036795689330380432804447191635988386466135980768690546956812506670850388817629464668650530305672615 : Int) = (-20783381971168988893237040415243894484542690238871888261123544085861207360220120573693987691386045955725985906557368811607456999065176 : Int) * 1 * 54398489850378985647923625888858243036795689330380432804447191635988386466135980768690546956812506670850388817629464668650530305672615 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G033082P01LogY * q11EdgeS005G033082P01LogH0)) = N3.frac (-20783381971168988893237040415243894484542690238871888261123544085861207360220120573693987691386045955725985906557368811607456999065176) (54398489850378985647923625888858243036795689330380432804447191635988386466135980768690546956812506670850388817629464668650530305672615) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (924939650253 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (392067429946760332088504299677632412186622422070598347679845350972461026487981397510637157883283896746747439140783838320799288579832252207947441 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (362638711530549079972355299985716023974991278035346983777435852945596135274466882721458897659750549252043540874200006244714992794441260426628193105546352573 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (174571977523 : Int) * (801114105718719976336277794891867911675684715304105158405066703515505460733239514210244033021285107630908894946314109396975020812230321 : Int) * (362638711530549079972355299985716023974991278035346983777435852945596135274466882721458897659750549252043540874200006244714992794441260426628193105546352573 : Int) = (139852073656886629469307779099347169292532581385702899822717659095424524373106847573686160428936653589917663388628714997346486417425128801111074883 : Int) * 924939650253 * 392067429946760332088504299677632412186622422070598347679845350972461026487981397510637157883283896746747439140783838320799288579832252207947441 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G033082P01LogY) * q11EdgeS005G033082P01LogP6) = N3.frac (139852073656886629469307779099347169292532581385702899822717659095424524373106847573686160428936653589917663388628714997346486417425128801111074883) (362638711530549079972355299985716023974991278035346983777435852945596135274466882721458897659750549252043540874200006244714992794441260426628193105546352573) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (924939650253 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (924939650253 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (855513356610141962964009 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-174571977523 : Int) * (-174571977523 : Int) * (855513356610141962964009 : Int) = (30475375336290817215529 : Int) * 924939650253 * 924939650253 := by decide +kernel
  have hBridge37 : (q11EdgeS005G033082P01LogY * q11EdgeS005G033082P01LogY) = N3.frac (30475375336290817215529) (855513356610141962964009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G033082P01LogY ^ 2) = (q11EdgeS005G033082P01LogY * q11EdgeS005G033082P01LogY) := pow_two q11EdgeS005G033082P01LogY
  have hBridge39 : (q11EdgeS005G033082P01LogY ^ 2) = N3.frac (30475375336290817215529) (855513356610141962964009) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (855513356610141962964009 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (855513356610141962964009 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 855513356610141962964009 - (30475375336290817215529 : Int) * 1) * (855513356610141962964009 : Int) = (825037981273851145748480 : Int) * 1 * 855513356610141962964009 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G033082P01LogY ^ 2)) = N3.frac (825037981273851145748480) (855513356610141962964009) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (362638711530549079972355299985716023974991278035346983777435852945596135274466882721458897659750549252043540874200006244714992794441260426628193105546352573 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (855513356610141962964009 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (349720677276644876698474525187353638157859005233099028404600632474591035141488555436470439764246467686880317648282074005730324354060328604006567813641666560 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (825037981273851145748480 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (139852073656886629469307779099347169292532581385702899822717659095424524373106847573686160428936653589917663388628714997346486417425128801111074883 : Int) * 855513356610141962964009 * (349720677276644876698474525187353638157859005233099028404600632474591035141488555436470439764246467686880317648282074005730324354060328604006567813641666560 : Int) = (139852073656886629469307779099347169292532581385702899822717659095424524373106847573686160428936653589917663388628714997346486417425128801111074883 : Int) * 362638711530549079972355299985716023974991278035346983777435852945596135274466882721458897659750549252043540874200006244714992794441260426628193105546352573 * (825037981273851145748480 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G033082P01LogY) * q11EdgeS005G033082P01LogP6) / ((1 : Rat) - (q11EdgeS005G033082P01LogY ^ 2))) = N3.frac (139852073656886629469307779099347169292532581385702899822717659095424524373106847573686160428936653589917663388628714997346486417425128801111074883) (349720677276644876698474525187353638157859005233099028404600632474591035141488555436470439764246467686880317648282074005730324354060328604006567813641666560) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (349720677276644876698474525187353638157859005233099028404600632474591035141488555436470439764246467686880317648282074005730324354060328604006567813641666560 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (174860338638322438349237262593676819078929502616549514202300316237295517570744277718235219882123233843440158824141037002865162177030164302003283906820833280 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (139852073656886629469307779099347169292532581385702899822717659095424524373106847573686160428936653589917663388628714997346486417425128801111074883 : Int) * (174860338638322438349237262593676819078929502616549514202300316237295517570744277718235219882123233843440158824141037002865162177030164302003283906820833280 : Int) = (139852073656886629469307779099347169292532581385702899822717659095424524373106847573686160428936653589917663388628714997346486417425128801111074883 : Int) * 1 * 349720677276644876698474525187353638157859005233099028404600632474591035141488555436470439764246467686880317648282074005730324354060328604006567813641666560 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G033082P01LogY) * q11EdgeS005G033082P01LogP6) / ((1 : Rat) - (q11EdgeS005G033082P01LogY ^ 2)))) = N3.frac (139852073656886629469307779099347169292532581385702899822717659095424524373106847573686160428936653589917663388628714997346486417425128801111074883) (174860338638322438349237262593676819078929502616549514202300316237295517570744277718235219882123233843440158824141037002865162177030164302003283906820833280) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-1 : Rat) = N3.frac (-1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-1 : Int)
  have hBridge61 : (q11EdgeS005G033082P01LogK : Rat) = (-1 : Rat) := by simp only [q11EdgeS005G033082P01LogK, Int.cast_ofNat, Int.cast_neg, Int.cast_one]
  have hBridge62 : (q11EdgeS005G033082P01LogK : Rat) = N3.frac (-1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (-1 : Int) * 1 < (0 : Int) * 1 := by decide +kernel
  have hBridge66 : (q11EdgeS005G033082P01LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((750367672731 : Int) * 549755813888 - (375183836365 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge71 : (q11EdgeS005G033082P01LogUp - q11EdgeS005G033082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (750367672730 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (375183836365 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 549755813888 * (750367672730 : Int) = (1 : Int) * 1099511627776 * (375183836365 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G033082P01LogUp - q11EdgeS005G033082P01LogDown) / q11EdgeS005G033082P01LogDown) = N3.frac (1) (750367672730) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (54398489850378985647923625888858243036795689330380432804447191635988386466135980768690546956812506670850388817629464668650530305672615 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (174860338638322438349237262593676819078929502616549514202300316237295517570744277718235219882123233843440158824141037002865162177030164302003283906820833280 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (2692849215030165550578253843942623013815514340294862518715424870054350970589461876860822386184697801188978445891771969844123497526264530250850572165040832512 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-20783381971168988893237040415243894484542690238871888261123544085861207360220120573693987691386045955725985906557368811607456999065176 : Int) * 174860338638322438349237262593676819078929502616549514202300316237295517570744277718235219882123233843440158824141037002865162177030164302003283906820833280 - (139852073656886629469307779099347169292532581385702899822717659095424524373106847573686160428936653589917663388628714997346486417425128801111074883 : Int) * 54398489850378985647923625888858243036795689330380432804447191635988386466135980768690546956812506670850388817629464668650530305672615) * (2692849215030165550578253843942623013815514340294862518715424870054350970589461876860822386184697801188978445891771969844123497526264530250850572165040832512 : Int) = (-1028824772485918880613292656624981922672347177015415017881877007436351567674847768411514649006469212772774507134373283107324415497482040365979051050319929147 : Int) * 54398489850378985647923625888858243036795689330380432804447191635988386466135980768690546956812506670850388817629464668650530305672615 * 174860338638322438349237262593676819078929502616549514202300316237295517570744277718235219882123233843440158824141037002865162177030164302003283906820833280 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G033082P01LogY * q11EdgeS005G033082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G033082P01LogY) * q11EdgeS005G033082P01LogP6) / ((1 : Rat) - (q11EdgeS005G033082P01LogY ^ 2))))) = N3.frac (-1028824772485918880613292656624981922672347177015415017881877007436351567674847768411514649006469212772774507134373283107324415497482040365979051050319929147) (2692849215030165550578253843942623013815514340294862518715424870054350970589461876860822386184697801188978445891771969844123497526264530250850572165040832512) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (-1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G033082P01LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2692849215030165550578253843942623013815514340294862518715424870054350970589461876860822386184697801188978445891771969844123497526264530250850572165040832512 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (1284050567164500022210242197009383685024029894015723475797378954913306699080210627012644951908444309801568243928800568506299732936031594396043096621056000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-1028824772485918880613292656624981922672347177015415017881877007436351567674847768411514649006469212772774507134373283107324415497482040365979051050319929147 : Int) * 500000000000000000000 + (-346573590279972654709 : Int) * 2692849215030165550578253843942623013815514340294862518715424870054350970589461876860822386184697801188978445891771969844123497526264530250850572165040832512) * (1284050567164500022210242197009383685024029894015723475797378954913306699080210627012644951908444309801568243928800568506299732936031594396043096621056000000000000000000000 : Int) = (-1380617911127634064605637141847741996750961261153133014327237089640746490679317571057789700965982274233459121116935917560589162814243494269718822346179686344233152047889783 : Int) * 2692849215030165550578253843942623013815514340294862518715424870054350970589461876860822386184697801188978445891771969844123497526264530250850572165040832512 * 500000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G033082P01LogY * q11EdgeS005G033082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G033082P01LogY) * q11EdgeS005G033082P01LogP6) / ((1 : Rat) - (q11EdgeS005G033082P01LogY ^ 2))))) + ((q11EdgeS005G033082P01LogK : Rat) * L2.hi)) = N3.frac (-1380617911127634064605637141847741996750961261153133014327237089640746490679317571057789700965982274233459121116935917560589162814243494269718822346179686344233152047889783) (1284050567164500022210242197009383685024029894015723475797378954913306699080210627012644951908444309801568243928800568506299732936031594396043096621056000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (54398489850378985647923625888858243036795689330380432804447191635988386466135980768690546956812506670850388817629464668650530305672615 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (174860338638322438349237262593676819078929502616549514202300316237295517570744277718235219882123233843440158824141037002865162177030164302003283906820833280 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (13464246075150827752891269219713115069077571701474312593577124350271754852947309384304111930923489005944892229458859849220617487631322651254252860825204162560 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-20783381971168988893237040415243894484542690238871888261123544085861207360220120573693987691386045955725985906557368811607456999065176 : Int) * 174860338638322438349237262593676819078929502616549514202300316237295517570744277718235219882123233843440158824141037002865162177030164302003283906820833280 + (139852073656886629469307779099347169292532581385702899822717659095424524373106847573686160428936653589917663388628714997346486417425128801111074883 : Int) * 54398489850378985647923625888858243036795689330380432804447191635988386466135980768690546956812506670850388817629464668650530305672615) * (13464246075150827752891269219713115069077571701474312593577124350271754852947309384304111930923489005944892229458859849220617487631322651254252860825204162560 : Int) = (-5144123840892375059905922344851511632062271814027057556011138464483238337678862088599118718684677357807627882824546253687799967896051293546425419880494113753 : Int) * 54398489850378985647923625888858243036795689330380432804447191635988386466135980768690546956812506670850388817629464668650530305672615 * 174860338638322438349237262593676819078929502616549514202300316237295517570744277718235219882123233843440158824141037002865162177030164302003283906820833280 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G033082P01LogY * q11EdgeS005G033082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G033082P01LogY) * q11EdgeS005G033082P01LogP6) / ((1 : Rat) - (q11EdgeS005G033082P01LogY ^ 2))))) = N3.frac (-5144123840892375059905922344851511632062271814027057556011138464483238337678862088599118718684677357807627882824546253687799967896051293546425419880494113753) (13464246075150827752891269219713115069077571701474312593577124350271754852947309384304111930923489005944892229458859849220617487631322651254252860825204162560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (13464246075150827752891269219713115069077571701474312593577124350271754852947309384304111930923489005944892229458859849220617487631322651254252860825204162560 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (750367672730 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (13464246075150827752891269219713115069077571701474312593577124350271754852947309384304111930923489005944892229458859849220617487631322651254252860825204162560 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-5144123840892375059905922344851511632062271814027057556011138464483238337678862088599118718684677357807627882824546253687799967896051293546425419880494113753 : Int) * 750367672730 + (1 : Int) * 13464246075150827752891269219713115069077571701474312593577124350271754852947309384304111930923489005944892229458859849220617487631322651254252860825204162560) * (13464246075150827752891269219713115069077571701474312593577124350271754852947309384304111930923489005944892229458859849220617487631322651254252860825204162560 : Int) = (-5144123840874431528268738420891435957681595839528006762259502488946591201568606867619314836529893805301475278109915782790089683685017066030322705150935147481 : Int) * 13464246075150827752891269219713115069077571701474312593577124350271754852947309384304111930923489005944892229458859849220617487631322651254252860825204162560 * 750367672730 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G033082P01LogY * q11EdgeS005G033082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G033082P01LogY) * q11EdgeS005G033082P01LogP6) / ((1 : Rat) - (q11EdgeS005G033082P01LogY ^ 2))))) + ((q11EdgeS005G033082P01LogUp - q11EdgeS005G033082P01LogDown) / q11EdgeS005G033082P01LogDown)) = N3.frac (-5144123840874431528268738420891435957681595839528006762259502488946591201568606867619314836529893805301475278109915782790089683685017066030322705150935147481) (13464246075150827752891269219713115069077571701474312593577124350271754852947309384304111930923489005944892229458859849220617487631322651254252860825204162560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (-1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G033082P01LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (13464246075150827752891269219713115069077571701474312593577124350271754852947309384304111930923489005944892229458859849220617487631322651254252860825204162560 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (1284050567164500022210242197009383685024029894015723475797378954913306699080210627012644951908444309801568243928800568506299732936031594396043096621056000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-5144123840874431528268738420891435957681595839528006762259502488946591201568606867619314836529893805301475278109915782790089683685017066030322705150935147481 : Int) * 1000000000000000000000 + (-693147180559945309417 : Int) * 13464246075150827752891269219713115069077571701474312593577124350271754852947309384304111930923489005944892229458859849220617487631322651254252860825204162560) * (1284050567164500022210242197009383685024029894015723475797378954913306699080210627012644951908444309801568243928800568506299732936031594396043096621056000000000000000000000 : Int) = (-1380617909071973542639543209857249702112038444421796283158589312089415833731303397665634038109365341560319418368363174931301701911852823908315054990423325250210949283299977 : Int) * 13464246075150827752891269219713115069077571701474312593577124350271754852947309384304111930923489005944892229458859849220617487631322651254252860825204162560 * 1000000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G033082P01LogY * q11EdgeS005G033082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G033082P01LogY) * q11EdgeS005G033082P01LogP6) / ((1 : Rat) - (q11EdgeS005G033082P01LogY ^ 2))))) + ((q11EdgeS005G033082P01LogUp - q11EdgeS005G033082P01LogDown) / q11EdgeS005G033082P01LogDown)) + ((q11EdgeS005G033082P01LogK : Rat) * L2.lo)) = N3.frac (-1380617909071973542639543209857249702112038444421796283158589312089415833731303397665634038109365341560319418368363174931301701911852823908315054990423325250210949283299977) (1284050567164500022210242197009383685024029894015723475797378954913306699080210627012644951908444309801568243928800568506299732936031594396043096621056000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1284050567164500022210242197009383685024029894015723475797378954913306699080210627012644951908444309801568243928800568506299732936031594396043096621056000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (-1182200674661 : Int) * 1284050567164500022210242197009383685024029894015723475797378954913306699080210627012644951908444309801568243928800568506299732936031594396043096621056000000000000000000000 ≤ (-1380617911127634064605637141847741996750961261153133014327237089640746490679317571057789700965982274233459121116935917560589162814243494269718822346179686344233152047889783 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (-1380617911127634064605637141847741996750961261153133014327237089640746490679317571057789700965982274233459121116935917560589162814243494269718822346179686344233152047889783 : Int) * 1099511627776 < ((-1182200674661 : Int)+1) * 1284050567164500022210242197009383685024029894015723475797378954913306699080210627012644951908444309801568243928800568506299732936031594396043096621056000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G033082P01LogY * q11EdgeS005G033082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G033082P01LogY) * q11EdgeS005G033082P01LogP6) / ((1 : Rat) - (q11EdgeS005G033082P01LogY ^ 2))))) + ((q11EdgeS005G033082P01LogK : Rat) * L2.hi))) = N3.frac (-1182200674661) 1099511627776 := root129_rdn_cert (-1182200674661 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1284050567164500022210242197009383685024029894015723475797378954913306699080210627012644951908444309801568243928800568506299732936031594396043096621056000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((-1182200672900 : Int)-1) * 1284050567164500022210242197009383685024029894015723475797378954913306699080210627012644951908444309801568243928800568506299732936031594396043096621056000000000000000000000 < (-1380617909071973542639543209857249702112038444421796283158589312089415833731303397665634038109365341560319418368363174931301701911852823908315054990423325250210949283299977 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (-1380617909071973542639543209857249702112038444421796283158589312089415833731303397665634038109365341560319418368363174931301701911852823908315054990423325250210949283299977 : Int) * 1099511627776 ≤ (-1182200672900 : Int) * 1284050567164500022210242197009383685024029894015723475797378954913306699080210627012644951908444309801568243928800568506299732936031594396043096621056000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G033082P01LogY * q11EdgeS005G033082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G033082P01LogY) * q11EdgeS005G033082P01LogP6) / ((1 : Rat) - (q11EdgeS005G033082P01LogY ^ 2))))) + ((q11EdgeS005G033082P01LogUp - q11EdgeS005G033082P01LogDown) / q11EdgeS005G033082P01LogDown)) + ((q11EdgeS005G033082P01LogK : Rat) * L2.lo))) = N3.frac (-1182200672900) 1099511627776 := root129_rup_cert (-1182200672900 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G033082P01LogPositive.lo = N3.frac (-1182200674661) (1099511627776) := by simp only [q11EdgeS005G033082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G033082P01LogPositive.hi = N3.frac (-295550168225) (274877906944) := by simp only [q11EdgeS005G033082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (-1182200674661 : Int) * 1099511627776 = (-1182200674661 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G033082P01LogY * q11EdgeS005G033082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G033082P01LogY) * q11EdgeS005G033082P01LogP6) / ((1 : Rat) - (q11EdgeS005G033082P01LogY ^ 2))))) + ((q11EdgeS005G033082P01LogK : Rat) * L2.hi))) = q11EdgeS005G033082P01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (-1182200672900 : Int) * 274877906944 = (-295550168225 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G033082P01LogY * q11EdgeS005G033082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G033082P01LogY) * q11EdgeS005G033082P01LogP6) / ((1 : Rat) - (q11EdgeS005G033082P01LogY ^ 2))))) + ((q11EdgeS005G033082P01LogUp - q11EdgeS005G033082P01LogDown) / q11EdgeS005G033082P01LogDown)) + ((q11EdgeS005G033082P01LogK : Rat) * L2.lo))) = q11EdgeS005G033082P01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G033082P01LogValue : QI := ⟨((-1182200674661 : Rat) / 1099511627776), ((-295550168225 : Rat) / 274877906944)⟩
theorem q11EdgeS005G033082P01LogValue_exact : logI q11EdgeS005G033082P01LogArgument = q11EdgeS005G033082P01LogValue := by
  refine q11LogI082_exact q11EdgeS005G033082P01LogArgument q11EdgeS005G033082P01LogK q11EdgeS005G033082P01LogPositive q11EdgeS005G033082P01LogValue q11EdgeS005G033082P01LogK_exact q11EdgeS005G033082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G033082P01LogArgument = N3.frac (3348778178724619772261783380772952174917799089) (9813910380627622814375953086935409565506250000) := by simp only [q11EdgeS005G033082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (9813910380627622814375953086935409565506250000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 9813910380627622814375953086935409565506250000 < (3348778178724619772261783380772952174917799089 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G033082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G033082P01LogPositive.lo = N3.frac (-1182200674661) (1099511627776) := by simp only [q11EdgeS005G033082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G033082P01LogPositive.hi = N3.frac (-295550168225) (274877906944) := by simp only [q11EdgeS005G033082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G033082P01LogValue.lo = N3.frac (-1182200674661) (1099511627776) := by simp only [q11EdgeS005G033082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G033082P01LogValue.hi = N3.frac (-295550168225) (274877906944) := by simp only [q11EdgeS005G033082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-1182200674661 : Int) * 1099511627776 = (-1182200674661 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G033082P01LogPositive.lo = q11EdgeS005G033082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-295550168225 : Int) * 274877906944 = (-295550168225 : Int) * 274877906944 := by decide +kernel
  have hBridge20 : q11EdgeS005G033082P01LogPositive.hi = q11EdgeS005G033082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G033082P01AtanMagnitude : Rat := ((45637533840701247103033 : Rat) / 35580804988975000000000)
def q11EdgeS005G033082P01AtanReduced : Rat := ((35580804988975000000000 : Rat) / 45637533840701247103033)
def q11EdgeS005G033082P01AtanRatio : Rat := ((5410618433796258690901 : Rat) / 289292550329729988412132)
def q11EdgeS005G033082P01AtanDown : Rat := ((20564089447 : Rat) / 1099511627776)
def q11EdgeS005G033082P01AtanUp : Rat := ((2570511181 : Rat) / 137438953472)
def q11EdgeS005G033082P01AtanIndex : Nat := 3
theorem q11EdgeS005G033082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G033082P01AtanArgument = q11EdgeS005G033082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS005G033082P01AtanArgument = N3.frac (-45637533840701247103033) (35580804988975000000000) := by simp only [q11EdgeS005G033082P01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (35580804988975000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-45637533840701247103033 : Int) * 1 < (0 : Int) * 35580804988975000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G033082P01AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G033082P01AtanArgument) = N3.frac (45637533840701247103033) (35580804988975000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-45637533840701247103033) (35580804988975000000000))
  have hBridge8 : q11EdgeS005G033082P01AtanMagnitude = N3.frac (45637533840701247103033) (35580804988975000000000) := by simp only [q11EdgeS005G033082P01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (35580804988975000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (35580804988975000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (45637533840701247103033 : Int) * 35580804988975000000000 = (45637533840701247103033 : Int) * 35580804988975000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G033082P01AtanArgument) = q11EdgeS005G033082P01AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G033082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS005G033082P01AtanMagnitude = q11EdgeS005G033082P01AtanReduced := by
  have hBridge1 : q11EdgeS005G033082P01AtanMagnitude = N3.frac (45637533840701247103033) (35580804988975000000000) := by simp only [q11EdgeS005G033082P01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (35580804988975000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 35580804988975000000000 < (45637533840701247103033 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G033082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (35580804988975000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (45637533840701247103033 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (45637533840701247103033 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 35580804988975000000000 * (45637533840701247103033 : Int) = (35580804988975000000000 : Int) * 1 * (45637533840701247103033 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G033082P01AtanMagnitude) = N3.frac (35580804988975000000000) (45637533840701247103033) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G033082P01AtanReduced = N3.frac (35580804988975000000000) (45637533840701247103033) := by simp only [q11EdgeS005G033082P01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (45637533840701247103033 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (45637533840701247103033 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (35580804988975000000000 : Int) * 45637533840701247103033 = (35580804988975000000000 : Int) * 45637533840701247103033 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G033082P01AtanMagnitude) = q11EdgeS005G033082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G033082P01AtanIndex_exact : atIdx q11EdgeS005G033082P01AtanReduced = q11EdgeS005G033082P01AtanIndex := by
  have hBridge1 : q11EdgeS005G033082P01AtanReduced = N3.frac (35580804988975000000000) (45637533840701247103033) := by simp only [q11EdgeS005G033082P01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (45637533840701247103033 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 45637533840701247103033 ≤ (35580804988975000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G033082P01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (45637533840701247103033 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 45637533840701247103033 ≤ (35580804988975000000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G033082P01AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (45637533840701247103033 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 45637533840701247103033 ≤ (35580804988975000000000 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G033082P01AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G033082P01AtanIndex]
theorem q11EdgeS005G033082P01AtanRatio_exact : (q11EdgeS005G033082P01AtanReduced - (q11EdgeS005G033082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS005G033082P01AtanReduced * ((q11EdgeS005G033082P01AtanIndex : Rat) / 4)) = q11EdgeS005G033082P01AtanRatio := by
  have hBridge1 : q11EdgeS005G033082P01AtanReduced = N3.frac (35580804988975000000000) (45637533840701247103033) := by simp only [q11EdgeS005G033082P01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G033082P01AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G033082P01AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G033082P01AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G033082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (45637533840701247103033 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (182550135362804988412132 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((35580804988975000000000 : Int) * 4 - (3 : Int) * 45637533840701247103033) * (182550135362804988412132 : Int) = (5410618433796258690901 : Int) * 45637533840701247103033 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G033082P01AtanReduced - ((q11EdgeS005G033082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (5410618433796258690901) (182550135362804988412132) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (45637533840701247103033 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (45637533840701247103033 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (35580804988975000000000 : Int) * (3 : Int) * (45637533840701247103033 : Int) = (26685603741731250000000 : Int) * 45637533840701247103033 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G033082P01AtanReduced * ((q11EdgeS005G033082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (26685603741731250000000) (45637533840701247103033) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (45637533840701247103033 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (45637533840701247103033 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 45637533840701247103033 + (26685603741731250000000 : Int) * 1) * (45637533840701247103033 : Int) = (72323137582432497103033 : Int) * 1 * 45637533840701247103033 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G033082P01AtanReduced * ((q11EdgeS005G033082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (72323137582432497103033) (45637533840701247103033) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (182550135362804988412132 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (45637533840701247103033 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (289292550329729988412132 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (72323137582432497103033 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5410618433796258690901 : Int) * 45637533840701247103033 * (289292550329729988412132 : Int) = (5410618433796258690901 : Int) * 182550135362804988412132 * (72323137582432497103033 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G033082P01AtanReduced - ((q11EdgeS005G033082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G033082P01AtanReduced * ((q11EdgeS005G033082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (5410618433796258690901) (289292550329729988412132) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G033082P01AtanRatio = N3.frac (5410618433796258690901) (289292550329729988412132) := by simp only [q11EdgeS005G033082P01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (289292550329729988412132 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (289292550329729988412132 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (5410618433796258690901 : Int) * 289292550329729988412132 = (5410618433796258690901 : Int) * 289292550329729988412132 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G033082P01AtanReduced - ((q11EdgeS005G033082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G033082P01AtanReduced * ((q11EdgeS005G033082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G033082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G033082P01AtanDown_exact : rdn q11EdgeS005G033082P01AtanRatio = q11EdgeS005G033082P01AtanDown := by
  have hBridge1 : q11EdgeS005G033082P01AtanRatio = N3.frac (5410618433796258690901) (289292550329729988412132) := by simp only [q11EdgeS005G033082P01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (289292550329729988412132 : Nat) := by decide +kernel
  have hInt3 : (20564089447 : Int) * 289292550329729988412132 ≤ (5410618433796258690901 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (5410618433796258690901 : Int) * 1099511627776 < ((20564089447 : Int)+1) * 289292550329729988412132 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G033082P01AtanRatio) = N3.frac (20564089447) 1099511627776 := root129_rdn_cert (20564089447 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G033082P01AtanDown = N3.frac (20564089447) (1099511627776) := by simp only [q11EdgeS005G033082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (20564089447 : Int) * 1099511627776 = (20564089447 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G033082P01AtanRatio) = q11EdgeS005G033082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G033082P01AtanUp_exact : rup q11EdgeS005G033082P01AtanRatio = q11EdgeS005G033082P01AtanUp := by
  have hBridge1 : q11EdgeS005G033082P01AtanRatio = N3.frac (5410618433796258690901) (289292550329729988412132) := by simp only [q11EdgeS005G033082P01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (289292550329729988412132 : Nat) := by decide +kernel
  have hInt3 : ((20564089448 : Int)-1) * 289292550329729988412132 < (5410618433796258690901 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (5410618433796258690901 : Int) * 1099511627776 ≤ (20564089448 : Int) * 289292550329729988412132 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G033082P01AtanRatio) = N3.frac (20564089448) 1099511627776 := root129_rup_cert (20564089448 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G033082P01AtanUp = N3.frac (2570511181) (137438953472) := by simp only [q11EdgeS005G033082P01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (20564089448 : Int) * 137438953472 = (2570511181 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G033082P01AtanRatio) = q11EdgeS005G033082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G033082P01AtanH0 : Rat := ((813313888149293619024748738940146950375105688893796641984580294302120231385148492345063969846381293025613311335507865607743 : Rat) / (315 * 2 ^ 400))
def q11EdgeS005G033082P01AtanH1 : Rat := ((224231578982026672079440206575268574303653649406982689793954261108229334350347391834924758714526033 : Rat) / (315 * 2 ^ 320))
def q11EdgeS005G033082P01AtanH2 : Rat := ((111283560737276272275513956633133310626550088385584971472478671164092554783 : Rat) / (315 * 2 ^ 240))
def q11EdgeS005G033082P01AtanH3 : Rat := ((13149937131307287031603548697828228429114887308669 : Rat) / (63 * 2 ^ 160))
def q11EdgeS005G033082P01AtanH4 : Rat := ((1208579825435260270079605 : Rat) / (9 * 2 ^ 80))
def q11EdgeS005G033082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G033082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G033082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G033082P01AtanP1 : Rat := ((422881774784216765809 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G033082P01AtanP2 : Rat := ((178828995444649030866700866107927951424481 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G033082P01AtanP3 : Rat := ((75623522976511797420766276648447412975588751909791344326370129 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G033082P01AtanP4 : Rat := ((31979809611742303832944950354116933752567980386987643748915675299777130317046119361 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G033082P01AtanP5 : Rat := ((13523678645874939540630881751509610339370075657285312732115865555997861607356053070932456921577597728049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G033082P01AtanP6 : Rat := ((5718917227379007744593014059899573432998343460189656706613871839402905748506523783714799399981327240821530715244213103476641 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G033082P01AtanH6_exact : hsum (-q11EdgeS005G033082P01AtanDown ^ 2) 6 0 = q11EdgeS005G033082P01AtanH6 := by
  have hBridge1 : q11EdgeS005G033082P01AtanDown = N3.frac (20564089447) (1099511627776) := by simp only [q11EdgeS005G033082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20564089447 : Int) * (20564089447 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (422881774784216765809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G033082P01AtanDown * q11EdgeS005G033082P01AtanDown) = N3.frac (422881774784216765809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P01AtanDown ^ 2) = (q11EdgeS005G033082P01AtanDown * q11EdgeS005G033082P01AtanDown) := pow_two q11EdgeS005G033082P01AtanDown
  have hBridge8 : (q11EdgeS005G033082P01AtanDown ^ 2) = N3.frac (422881774784216765809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G033082P01AtanDown ^ 2)) = N3.frac (-422881774784216765809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (422881774784216765809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G033082P01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G033082P01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G033082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G033082P01AtanH5_exact : hsum (-q11EdgeS005G033082P01AtanDown ^ 2) 5 1 = q11EdgeS005G033082P01AtanH5 := by
  have hBridge1 : q11EdgeS005G033082P01AtanDown = N3.frac (20564089447) (1099511627776) := by simp only [q11EdgeS005G033082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20564089447 : Int) * (20564089447 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (422881774784216765809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G033082P01AtanDown * q11EdgeS005G033082P01AtanDown) = N3.frac (422881774784216765809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P01AtanDown ^ 2) = (q11EdgeS005G033082P01AtanDown * q11EdgeS005G033082P01AtanDown) := pow_two q11EdgeS005G033082P01AtanDown
  have hBridge8 : (q11EdgeS005G033082P01AtanDown ^ 2) = N3.frac (422881774784216765809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G033082P01AtanDown ^ 2)) = N3.frac (-422881774784216765809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (422881774784216765809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G033082P01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G033082P01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G033082P01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G033082P01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-422881774784216765809 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G033082P01AtanDown ^ 2)) * q11EdgeS005G033082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G033082P01AtanDown ^ 2)) * q11EdgeS005G033082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G033082P01AtanDown ^ 2)) * q11EdgeS005G033082P01AtanH6)) = q11EdgeS005G033082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G033082P01AtanDown ^ 2) 5 0 q11EdgeS005G033082P01AtanH6 q11EdgeS005G033082P01AtanH5 q11EdgeS005G033082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_44e216423821aaa2 : q11EdgeS005G033082P01AtanH4 = N3.frac (1208579825435260270079605) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G033082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082P01AtanH4_exact : hsum (-q11EdgeS005G033082P01AtanDown ^ 2) 4 2 = q11EdgeS005G033082P01AtanH4 := by
  have hBridge1 : q11EdgeS005G033082P01AtanDown = N3.frac (20564089447) (1099511627776) := by simp only [q11EdgeS005G033082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20564089447 : Int) * (20564089447 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (422881774784216765809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G033082P01AtanDown * q11EdgeS005G033082P01AtanDown) = N3.frac (422881774784216765809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P01AtanDown ^ 2) = (q11EdgeS005G033082P01AtanDown * q11EdgeS005G033082P01AtanDown) := pow_two q11EdgeS005G033082P01AtanDown
  have hBridge8 : (q11EdgeS005G033082P01AtanDown ^ 2) = N3.frac (422881774784216765809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G033082P01AtanDown ^ 2)) = N3.frac (-422881774784216765809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (422881774784216765809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G033082P01AtanH4 = N3.frac (1208579825435260270079605) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_44e216423821aaa2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G033082P01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G033082P01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-422881774784216765809 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-38443797707656069619 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G033082P01AtanDown ^ 2)) * q11EdgeS005G033082P01AtanH5) = N3.frac (-38443797707656069619) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-38443797707656069619 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1208579825435260270079605 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G033082P01AtanDown ^ 2)) * q11EdgeS005G033082P01AtanH5)) = N3.frac (1208579825435260270079605) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1208579825435260270079605 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1208579825435260270079605 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G033082P01AtanDown ^ 2)) * q11EdgeS005G033082P01AtanH5)) = q11EdgeS005G033082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G033082P01AtanDown ^ 2) 4 1 q11EdgeS005G033082P01AtanH5 q11EdgeS005G033082P01AtanH4 q11EdgeS005G033082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_68fe379eb66ea61c : q11EdgeS005G033082P01AtanH3 = N3.frac (13149937131307287031603548697828228429114887308669) (((63 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G033082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082P01AtanH3_exact : hsum (-q11EdgeS005G033082P01AtanDown ^ 2) 3 3 = q11EdgeS005G033082P01AtanH3 := by
  have hBridge1 : q11EdgeS005G033082P01AtanDown = N3.frac (20564089447) (1099511627776) := by simp only [q11EdgeS005G033082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20564089447 : Int) * (20564089447 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (422881774784216765809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G033082P01AtanDown * q11EdgeS005G033082P01AtanDown) = N3.frac (422881774784216765809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P01AtanDown ^ 2) = (q11EdgeS005G033082P01AtanDown * q11EdgeS005G033082P01AtanDown) := pow_two q11EdgeS005G033082P01AtanDown
  have hBridge8 : (q11EdgeS005G033082P01AtanDown ^ 2) = N3.frac (422881774784216765809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G033082P01AtanDown ^ 2)) = N3.frac (-422881774784216765809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (422881774784216765809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G033082P01AtanH3 = N3.frac (13149937131307287031603548697828228429114887308669) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_68fe379eb66ea61c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G033082P01AtanH4 = N3.frac (1208579825435260270079605) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_44e216423821aaa2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-422881774784216765809 : Int) * (1208579825435260270079605 : Int) * (((9 * 2 ^ 160 : Nat) : Int) : Int) = (-511086381548461747087828088331249684072225445 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G033082P01AtanDown ^ 2)) * q11EdgeS005G033082P01AtanH4) = N3.frac (-511086381548461747087828088331249684072225445) (((9 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 160 : Nat) : Int) + (-511086381548461747087828088331249684072225445 : Int) * 7) * (((63 * 2 ^ 160 : Nat) : Int) : Int) = (13149937131307287031603548697828228429114887308669 : Int) * 7 * ((9 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G033082P01AtanDown ^ 2)) * q11EdgeS005G033082P01AtanH4)) = N3.frac (13149937131307287031603548697828228429114887308669) (((63 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (13149937131307287031603548697828228429114887308669 : Int) * ((63 * 2 ^ 160 : Nat) : Int) = (13149937131307287031603548697828228429114887308669 : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G033082P01AtanDown ^ 2)) * q11EdgeS005G033082P01AtanH4)) = q11EdgeS005G033082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G033082P01AtanDown ^ 2) 3 2 q11EdgeS005G033082P01AtanH4 q11EdgeS005G033082P01AtanH3 q11EdgeS005G033082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_31a519c6054e99e6 : q11EdgeS005G033082P01AtanH2 = N3.frac (111283560737276272275513956633133310626550088385584971472478671164092554783) (((315 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G033082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082P01AtanH2_exact : hsum (-q11EdgeS005G033082P01AtanDown ^ 2) 2 4 = q11EdgeS005G033082P01AtanH2 := by
  have hBridge1 : q11EdgeS005G033082P01AtanDown = N3.frac (20564089447) (1099511627776) := by simp only [q11EdgeS005G033082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20564089447 : Int) * (20564089447 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (422881774784216765809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G033082P01AtanDown * q11EdgeS005G033082P01AtanDown) = N3.frac (422881774784216765809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P01AtanDown ^ 2) = (q11EdgeS005G033082P01AtanDown * q11EdgeS005G033082P01AtanDown) := pow_two q11EdgeS005G033082P01AtanDown
  have hBridge8 : (q11EdgeS005G033082P01AtanDown ^ 2) = N3.frac (422881774784216765809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G033082P01AtanDown ^ 2)) = N3.frac (-422881774784216765809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (422881774784216765809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G033082P01AtanH2 = N3.frac (111283560737276272275513956633133310626550088385584971472478671164092554783) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_31a519c6054e99e6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G033082P01AtanH3 = N3.frac (13149937131307287031603548697828228429114887308669) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_68fe379eb66ea61c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-422881774784216765809 : Int) * (13149937131307287031603548697828228429114887308669 : Int) * (((63 * 2 ^ 240 : Nat) : Int) : Int) = (-5560868752388097646757182734111174116279423515804577836503903468498221 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G033082P01AtanDown ^ 2)) * q11EdgeS005G033082P01AtanH3) = N3.frac (-5560868752388097646757182734111174116279423515804577836503903468498221) (((63 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 240 : Nat) : Int) + (-5560868752388097646757182734111174116279423515804577836503903468498221 : Int) * 5) * (((315 * 2 ^ 240 : Nat) : Int) : Int) = (111283560737276272275513956633133310626550088385584971472478671164092554783 : Int) * 5 * ((63 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G033082P01AtanDown ^ 2)) * q11EdgeS005G033082P01AtanH3)) = N3.frac (111283560737276272275513956633133310626550088385584971472478671164092554783) (((315 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (111283560737276272275513956633133310626550088385584971472478671164092554783 : Int) * ((315 * 2 ^ 240 : Nat) : Int) = (111283560737276272275513956633133310626550088385584971472478671164092554783 : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G033082P01AtanDown ^ 2)) * q11EdgeS005G033082P01AtanH3)) = q11EdgeS005G033082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G033082P01AtanDown ^ 2) 2 3 q11EdgeS005G033082P01AtanH3 q11EdgeS005G033082P01AtanH2 q11EdgeS005G033082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_094ca5dc1b1c49be : q11EdgeS005G033082P01AtanH1 = N3.frac (224231578982026672079440206575268574303653649406982689793954261108229334350347391834924758714526033) (((315 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G033082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082P01AtanH1_exact : hsum (-q11EdgeS005G033082P01AtanDown ^ 2) 1 5 = q11EdgeS005G033082P01AtanH1 := by
  have hBridge1 : q11EdgeS005G033082P01AtanDown = N3.frac (20564089447) (1099511627776) := by simp only [q11EdgeS005G033082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20564089447 : Int) * (20564089447 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (422881774784216765809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G033082P01AtanDown * q11EdgeS005G033082P01AtanDown) = N3.frac (422881774784216765809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P01AtanDown ^ 2) = (q11EdgeS005G033082P01AtanDown * q11EdgeS005G033082P01AtanDown) := pow_two q11EdgeS005G033082P01AtanDown
  have hBridge8 : (q11EdgeS005G033082P01AtanDown ^ 2) = N3.frac (422881774784216765809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G033082P01AtanDown ^ 2)) = N3.frac (-422881774784216765809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (422881774784216765809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G033082P01AtanH1 = N3.frac (224231578982026672079440206575268574303653649406982689793954261108229334350347391834924758714526033) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_094ca5dc1b1c49be
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G033082P01AtanH2 = N3.frac (111283560737276272275513956633133310626550088385584971472478671164092554783) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_31a519c6054e99e6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-422881774784216765809 : Int) * (111283560737276272275513956633133310626550088385584971472478671164092554783 : Int) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (-47059789668886572037072572534397729630325440465851050485107713103736856619865917486260413814447 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G033082P01AtanDown ^ 2)) * q11EdgeS005G033082P01AtanH2) = N3.frac (-47059789668886572037072572534397729630325440465851050485107713103736856619865917486260413814447) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 320 : Nat) : Int) + (-47059789668886572037072572534397729630325440465851050485107713103736856619865917486260413814447 : Int) * 3) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (224231578982026672079440206575268574303653649406982689793954261108229334350347391834924758714526033 : Int) * 3 * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G033082P01AtanDown ^ 2)) * q11EdgeS005G033082P01AtanH2)) = N3.frac (224231578982026672079440206575268574303653649406982689793954261108229334350347391834924758714526033) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (224231578982026672079440206575268574303653649406982689793954261108229334350347391834924758714526033 : Int) * ((315 * 2 ^ 320 : Nat) : Int) = (224231578982026672079440206575268574303653649406982689793954261108229334350347391834924758714526033 : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G033082P01AtanDown ^ 2)) * q11EdgeS005G033082P01AtanH2)) = q11EdgeS005G033082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G033082P01AtanDown ^ 2) 1 4 q11EdgeS005G033082P01AtanH2 q11EdgeS005G033082P01AtanH1 q11EdgeS005G033082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_03a843e38062cdac : q11EdgeS005G033082P01AtanH0 = N3.frac (813313888149293619024748738940146950375105688893796641984580294302120231385148492345063969846381293025613311335507865607743) (((315 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G033082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082P01AtanH0_exact : hsum (-q11EdgeS005G033082P01AtanDown ^ 2) 0 6 = q11EdgeS005G033082P01AtanH0 := by
  have hBridge1 : q11EdgeS005G033082P01AtanDown = N3.frac (20564089447) (1099511627776) := by simp only [q11EdgeS005G033082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20564089447 : Int) * (20564089447 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (422881774784216765809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G033082P01AtanDown * q11EdgeS005G033082P01AtanDown) = N3.frac (422881774784216765809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P01AtanDown ^ 2) = (q11EdgeS005G033082P01AtanDown * q11EdgeS005G033082P01AtanDown) := pow_two q11EdgeS005G033082P01AtanDown
  have hBridge8 : (q11EdgeS005G033082P01AtanDown ^ 2) = N3.frac (422881774784216765809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G033082P01AtanDown ^ 2)) = N3.frac (-422881774784216765809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (422881774784216765809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G033082P01AtanH0 = N3.frac (813313888149293619024748738940146950375105688893796641984580294302120231385148492345063969846381293025613311335507865607743) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_03a843e38062cdac
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G033082P01AtanH1 = N3.frac (224231578982026672079440206575268574303653649406982689793954261108229334350347391834924758714526033) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_094ca5dc1b1c49be
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-422881774784216765809 : Int) * (224231578982026672079440206575268574303653649406982689793954261108229334350347391834924758714526033 : Int) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (-94823448082586716865800240801790038751635847408764557077403008183769550156483963274316436862123876696187835907594805697 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G033082P01AtanDown ^ 2)) * q11EdgeS005G033082P01AtanH1) = N3.frac (-94823448082586716865800240801790038751635847408764557077403008183769550156483963274316436862123876696187835907594805697) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 400 : Nat) : Int) + (-94823448082586716865800240801790038751635847408764557077403008183769550156483963274316436862123876696187835907594805697 : Int) * 1) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (813313888149293619024748738940146950375105688893796641984580294302120231385148492345063969846381293025613311335507865607743 : Int) * 1 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G033082P01AtanDown ^ 2)) * q11EdgeS005G033082P01AtanH1)) = N3.frac (813313888149293619024748738940146950375105688893796641984580294302120231385148492345063969846381293025613311335507865607743) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (813313888149293619024748738940146950375105688893796641984580294302120231385148492345063969846381293025613311335507865607743 : Int) * ((315 * 2 ^ 400 : Nat) : Int) = (813313888149293619024748738940146950375105688893796641984580294302120231385148492345063969846381293025613311335507865607743 : Int) * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G033082P01AtanDown ^ 2)) * q11EdgeS005G033082P01AtanH1)) = q11EdgeS005G033082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G033082P01AtanDown ^ 2) 0 5 q11EdgeS005G033082P01AtanH1 q11EdgeS005G033082P01AtanH0 q11EdgeS005G033082P01AtanH1_exact hBridge33
theorem q11EdgeS005G033082P01AtanP0_exact : (q11EdgeS005G033082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G033082P01AtanP0 := by
  have hBridge1 : q11EdgeS005G033082P01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G033082P01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G033082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_df1f6f71019f5310 : q11EdgeS005G033082P01AtanP1 = N3.frac (422881774784216765809) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G033082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082P01AtanP1_exact : (q11EdgeS005G033082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G033082P01AtanP1 := by
  have hBridge1 : q11EdgeS005G033082P01AtanP1 = N3.frac (422881774784216765809) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_df1f6f71019f5310
  have hBridge2 : q11EdgeS005G033082P01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G033082P01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G033082P01AtanDown = N3.frac (20564089447) (1099511627776) := by simp only [q11EdgeS005G033082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20564089447 : Int) * (20564089447 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (422881774784216765809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G033082P01AtanDown * q11EdgeS005G033082P01AtanDown) = N3.frac (422881774784216765809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082P01AtanDown ^ 2) = (q11EdgeS005G033082P01AtanDown * q11EdgeS005G033082P01AtanDown) := pow_two q11EdgeS005G033082P01AtanDown
  have hBridge10 : (q11EdgeS005G033082P01AtanDown ^ 2) = N3.frac (422881774784216765809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (422881774784216765809 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (422881774784216765809 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G033082P01AtanP0 * (q11EdgeS005G033082P01AtanDown ^ 2)) = N3.frac (422881774784216765809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (422881774784216765809 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (422881774784216765809 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G033082P01AtanP0 * (q11EdgeS005G033082P01AtanDown ^ 2)) = q11EdgeS005G033082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082P01AtanDown ^ 2) 0 q11EdgeS005G033082P01AtanP0 q11EdgeS005G033082P01AtanP1 q11EdgeS005G033082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_5064ee51ada68f40 : q11EdgeS005G033082P01AtanP2 = N3.frac (178828995444649030866700866107927951424481) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G033082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082P01AtanP2_exact : (q11EdgeS005G033082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G033082P01AtanP2 := by
  have hBridge1 : q11EdgeS005G033082P01AtanP2 = N3.frac (178828995444649030866700866107927951424481) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5064ee51ada68f40
  have hBridge2 : q11EdgeS005G033082P01AtanP1 = N3.frac (422881774784216765809) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_df1f6f71019f5310
  have hBridge3 : q11EdgeS005G033082P01AtanDown = N3.frac (20564089447) (1099511627776) := by simp only [q11EdgeS005G033082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20564089447 : Int) * (20564089447 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (422881774784216765809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G033082P01AtanDown * q11EdgeS005G033082P01AtanDown) = N3.frac (422881774784216765809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082P01AtanDown ^ 2) = (q11EdgeS005G033082P01AtanDown * q11EdgeS005G033082P01AtanDown) := pow_two q11EdgeS005G033082P01AtanDown
  have hBridge10 : (q11EdgeS005G033082P01AtanDown ^ 2) = N3.frac (422881774784216765809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (422881774784216765809 : Int) * (422881774784216765809 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (178828995444649030866700866107927951424481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G033082P01AtanP1 * (q11EdgeS005G033082P01AtanDown ^ 2)) = N3.frac (178828995444649030866700866107927951424481) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (178828995444649030866700866107927951424481 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (178828995444649030866700866107927951424481 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G033082P01AtanP1 * (q11EdgeS005G033082P01AtanDown ^ 2)) = q11EdgeS005G033082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082P01AtanDown ^ 2) 1 q11EdgeS005G033082P01AtanP1 q11EdgeS005G033082P01AtanP2 q11EdgeS005G033082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_82c50d44df899623 : q11EdgeS005G033082P01AtanP3 = N3.frac (75623522976511797420766276648447412975588751909791344326370129) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G033082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082P01AtanP3_exact : (q11EdgeS005G033082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G033082P01AtanP3 := by
  have hBridge1 : q11EdgeS005G033082P01AtanP3 = N3.frac (75623522976511797420766276648447412975588751909791344326370129) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_82c50d44df899623
  have hBridge2 : q11EdgeS005G033082P01AtanP2 = N3.frac (178828995444649030866700866107927951424481) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5064ee51ada68f40
  have hBridge3 : q11EdgeS005G033082P01AtanDown = N3.frac (20564089447) (1099511627776) := by simp only [q11EdgeS005G033082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20564089447 : Int) * (20564089447 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (422881774784216765809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G033082P01AtanDown * q11EdgeS005G033082P01AtanDown) = N3.frac (422881774784216765809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082P01AtanDown ^ 2) = (q11EdgeS005G033082P01AtanDown * q11EdgeS005G033082P01AtanDown) := pow_two q11EdgeS005G033082P01AtanDown
  have hBridge10 : (q11EdgeS005G033082P01AtanDown ^ 2) = N3.frac (422881774784216765809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (178828995444649030866700866107927951424481 : Int) * (422881774784216765809 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (75623522976511797420766276648447412975588751909791344326370129 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G033082P01AtanP2 * (q11EdgeS005G033082P01AtanDown ^ 2)) = N3.frac (75623522976511797420766276648447412975588751909791344326370129) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (75623522976511797420766276648447412975588751909791344326370129 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (75623522976511797420766276648447412975588751909791344326370129 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G033082P01AtanP2 * (q11EdgeS005G033082P01AtanDown ^ 2)) = q11EdgeS005G033082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082P01AtanDown ^ 2) 2 q11EdgeS005G033082P01AtanP2 q11EdgeS005G033082P01AtanP3 q11EdgeS005G033082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_3bbe957a28ccba23 : q11EdgeS005G033082P01AtanP4 = N3.frac (31979809611742303832944950354116933752567980386987643748915675299777130317046119361) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G033082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082P01AtanP4_exact : (q11EdgeS005G033082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G033082P01AtanP4 := by
  have hBridge1 : q11EdgeS005G033082P01AtanP4 = N3.frac (31979809611742303832944950354116933752567980386987643748915675299777130317046119361) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3bbe957a28ccba23
  have hBridge2 : q11EdgeS005G033082P01AtanP3 = N3.frac (75623522976511797420766276648447412975588751909791344326370129) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_82c50d44df899623
  have hBridge3 : q11EdgeS005G033082P01AtanDown = N3.frac (20564089447) (1099511627776) := by simp only [q11EdgeS005G033082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20564089447 : Int) * (20564089447 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (422881774784216765809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G033082P01AtanDown * q11EdgeS005G033082P01AtanDown) = N3.frac (422881774784216765809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082P01AtanDown ^ 2) = (q11EdgeS005G033082P01AtanDown * q11EdgeS005G033082P01AtanDown) := pow_two q11EdgeS005G033082P01AtanDown
  have hBridge10 : (q11EdgeS005G033082P01AtanDown ^ 2) = N3.frac (422881774784216765809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (75623522976511797420766276648447412975588751909791344326370129 : Int) * (422881774784216765809 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (31979809611742303832944950354116933752567980386987643748915675299777130317046119361 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G033082P01AtanP3 * (q11EdgeS005G033082P01AtanDown ^ 2)) = N3.frac (31979809611742303832944950354116933752567980386987643748915675299777130317046119361) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (31979809611742303832944950354116933752567980386987643748915675299777130317046119361 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (31979809611742303832944950354116933752567980386987643748915675299777130317046119361 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G033082P01AtanP3 * (q11EdgeS005G033082P01AtanDown ^ 2)) = q11EdgeS005G033082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082P01AtanDown ^ 2) 3 q11EdgeS005G033082P01AtanP3 q11EdgeS005G033082P01AtanP4 q11EdgeS005G033082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_5b7e472eb99d92bd : q11EdgeS005G033082P01AtanP5 = N3.frac (13523678645874939540630881751509610339370075657285312732115865555997861607356053070932456921577597728049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G033082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082P01AtanP5_exact : (q11EdgeS005G033082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G033082P01AtanP5 := by
  have hBridge1 : q11EdgeS005G033082P01AtanP5 = N3.frac (13523678645874939540630881751509610339370075657285312732115865555997861607356053070932456921577597728049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5b7e472eb99d92bd
  have hBridge2 : q11EdgeS005G033082P01AtanP4 = N3.frac (31979809611742303832944950354116933752567980386987643748915675299777130317046119361) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3bbe957a28ccba23
  have hBridge3 : q11EdgeS005G033082P01AtanDown = N3.frac (20564089447) (1099511627776) := by simp only [q11EdgeS005G033082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20564089447 : Int) * (20564089447 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (422881774784216765809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G033082P01AtanDown * q11EdgeS005G033082P01AtanDown) = N3.frac (422881774784216765809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082P01AtanDown ^ 2) = (q11EdgeS005G033082P01AtanDown * q11EdgeS005G033082P01AtanDown) := pow_two q11EdgeS005G033082P01AtanDown
  have hBridge10 : (q11EdgeS005G033082P01AtanDown ^ 2) = N3.frac (422881774784216765809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (31979809611742303832944950354116933752567980386987643748915675299777130317046119361 : Int) * (422881774784216765809 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (13523678645874939540630881751509610339370075657285312732115865555997861607356053070932456921577597728049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G033082P01AtanP4 * (q11EdgeS005G033082P01AtanDown ^ 2)) = N3.frac (13523678645874939540630881751509610339370075657285312732115865555997861607356053070932456921577597728049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13523678645874939540630881751509610339370075657285312732115865555997861607356053070932456921577597728049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (13523678645874939540630881751509610339370075657285312732115865555997861607356053070932456921577597728049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G033082P01AtanP4 * (q11EdgeS005G033082P01AtanDown ^ 2)) = q11EdgeS005G033082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082P01AtanDown ^ 2) 4 q11EdgeS005G033082P01AtanP4 q11EdgeS005G033082P01AtanP5 q11EdgeS005G033082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_1c6fe369f2cdef5b : q11EdgeS005G033082P01AtanP6 = N3.frac (5718917227379007744593014059899573432998343460189656706613871839402905748506523783714799399981327240821530715244213103476641) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G033082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082P01AtanP6_exact : (q11EdgeS005G033082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G033082P01AtanP6 := by
  have hBridge1 : q11EdgeS005G033082P01AtanP6 = N3.frac (5718917227379007744593014059899573432998343460189656706613871839402905748506523783714799399981327240821530715244213103476641) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_1c6fe369f2cdef5b
  have hBridge2 : q11EdgeS005G033082P01AtanP5 = N3.frac (13523678645874939540630881751509610339370075657285312732115865555997861607356053070932456921577597728049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5b7e472eb99d92bd
  have hBridge3 : q11EdgeS005G033082P01AtanDown = N3.frac (20564089447) (1099511627776) := by simp only [q11EdgeS005G033082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20564089447 : Int) * (20564089447 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (422881774784216765809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G033082P01AtanDown * q11EdgeS005G033082P01AtanDown) = N3.frac (422881774784216765809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082P01AtanDown ^ 2) = (q11EdgeS005G033082P01AtanDown * q11EdgeS005G033082P01AtanDown) := pow_two q11EdgeS005G033082P01AtanDown
  have hBridge10 : (q11EdgeS005G033082P01AtanDown ^ 2) = N3.frac (422881774784216765809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13523678645874939540630881751509610339370075657285312732115865555997861607356053070932456921577597728049 : Int) * (422881774784216765809 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (5718917227379007744593014059899573432998343460189656706613871839402905748506523783714799399981327240821530715244213103476641 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G033082P01AtanP5 * (q11EdgeS005G033082P01AtanDown ^ 2)) = N3.frac (5718917227379007744593014059899573432998343460189656706613871839402905748506523783714799399981327240821530715244213103476641) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5718917227379007744593014059899573432998343460189656706613871839402905748506523783714799399981327240821530715244213103476641 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (5718917227379007744593014059899573432998343460189656706613871839402905748506523783714799399981327240821530715244213103476641 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G033082P01AtanP5 * (q11EdgeS005G033082P01AtanDown ^ 2)) = q11EdgeS005G033082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082P01AtanDown ^ 2) 5 q11EdgeS005G033082P01AtanP5 q11EdgeS005G033082P01AtanP6 q11EdgeS005G033082P01AtanP5_exact hBridge19
def q11EdgeS005G033082P01AtanSeries : QI := ⟨((262851632131458041929470196937870409615678822893051886011283262153122342565270383576800543738979015974696986044764445305643649864445002544241701274534456887843 : Rat) / (4095 * 2 ^ 520)), ((262851632144241602243088275850382451297838686292288030575161712377571035892918670438375263690288588611045332397247229692997129935658658132015071363549152900573 : Rat) / (4095 * 2 ^ 520))⟩
def q11EdgeS005G033082P01AtanShifted : QI := ⟨((887650768950899295730674217293386252119237587021131117902576840573738055821735258678317977146572268397302422378810024793327114625299336019014007066391195079295147203426890419 : Rat) / (390529632568359375 * 2 ^ 520)), ((887650768952118431046347449574272851190128519608311760714946913796994368302030769046117461363197126624371255464512645546488496753899238424238270959465623241005528265259896141 : Rat) / (390529632568359375 * 2 ^ 520))⟩
def q11EdgeS005G033082P01AtanPositive : QI := ⟨((1217928592726108562587558789322581553985274463476408835456669661355061736623851199372846715700428996238053910535292181218077795560621861158225708311317553499311282619480650419 : Rat) / (390529632568359375 * 2 ^ 520)), ((1217928592727327697909934288873135503535017401967843987533203309167591224260613748816823033865192425616246239135032090733005618174972942808841344537169682003298353841552903501 : Rat) / (390529632568359375 * 2 ^ 520))⟩
def q11EdgeS005G033082P01AtanValue : QI := ⟨((-499505091197 : Rat) / 549755813888), ((-124876272799 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_c4a76c35080dbe51 : q11EdgeS005G033082P01AtanSeries.lo = N3.frac (262851632131458041929470196937870409615678822893051886011283262153122342565270383576800543738979015974696986044764445305643649864445002544241701274534456887843) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G033082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_987850d74e92502a : q11EdgeS005G033082P01AtanSeries.hi = N3.frac (262851632144241602243088275850382451297838686292288030575161712377571035892918670438375263690288588611045332397247229692997129935658658132015071363549152900573) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G033082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082P01AtanSeries_exact : atser q11EdgeS005G033082P01AtanRatio = q11EdgeS005G033082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G033082P01AtanRatio q11EdgeS005G033082P01AtanDown q11EdgeS005G033082P01AtanUp q11EdgeS005G033082P01AtanH0 q11EdgeS005G033082P01AtanP6 q11EdgeS005G033082P01AtanSeries
    q11EdgeS005G033082P01AtanDown_exact q11EdgeS005G033082P01AtanUp_exact q11EdgeS005G033082P01AtanH0_exact q11EdgeS005G033082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G033082P01AtanDown = N3.frac (20564089447) (1099511627776) := by simp only [q11EdgeS005G033082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G033082P01AtanUp = N3.frac (2570511181) (137438953472) := by simp only [q11EdgeS005G033082P01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G033082P01AtanH0 = N3.frac (813313888149293619024748738940146950375105688893796641984580294302120231385148492345063969846381293025613311335507865607743) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_03a843e38062cdac
  have hBridge7 : q11EdgeS005G033082P01AtanP6 = N3.frac (5718917227379007744593014059899573432998343460189656706613871839402905748506523783714799399981327240821530715244213103476641) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_1c6fe369f2cdef5b
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (20564089447 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G033082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (20564089447 : Int) * (813313888149293619024748738940146950375105688893796641984580294302120231385148492345063969846381293025613311335507865607743 : Int) * (((315 * 2 ^ 440 : Nat) : Int) : Int) = (16725059544389427271491273974265633866837943588490588629199144766782384879952530303961090264857895759046229396337242775529682067788121 : Int) * 1099511627776 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G033082P01AtanDown * q11EdgeS005G033082P01AtanH0) = N3.frac (16725059544389427271491273974265633866837943588490588629199144766782384879952530303961090264857895759046229396337242775529682067788121) (((315 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (20564089447 : Int) * (5718917227379007744593014059899573432998343460189656706613871839402905748506523783714799399981327240821530715244213103476641 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (117604325403811152629916471739103443913322796318167584099031096996475772883998641751344016798877943510031667391739884709023112199107527 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G033082P01AtanDown * q11EdgeS005G033082P01AtanP6) = N3.frac (117604325403811152629916471739103443913322796318167584099031096996475772883998641751344016798877943510031667391739884709023112199107527) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (117604325403811152629916471739103443913322796318167584099031096996475772883998641751344016798877943510031667391739884709023112199107527 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (117604325403811152629916471739103443913322796318167584099031096996475772883998641751344016798877943510031667391739884709023112199107527 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G033082P01AtanDown * q11EdgeS005G033082P01AtanP6) / (13 : Rat)) = N3.frac (117604325403811152629916471739103443913322796318167584099031096996475772883998641751344016798877943510031667391739884709023112199107527) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : ((16725059544389427271491273974265633866837943588490588629199144766782384879952530303961090264857895759046229396337242775529682067788121 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (117604325403811152629916471739103443913322796318167584099031096996475772883998641751344016798877943510031667391739884709023112199107527 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (262851632131458041929470196937870409615678822893051886011283262153122342565270383576800543738979015974696986044764445305643649864445002544241701274534456887843 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G033082P01AtanDown * q11EdgeS005G033082P01AtanH0) - ((q11EdgeS005G033082P01AtanDown * q11EdgeS005G033082P01AtanP6) / (13 : Rat))) = N3.frac (262851632131458041929470196937870409615678822893051886011283262153122342565270383576800543738979015974696986044764445305643649864445002544241701274534456887843) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt37 : ((16725059544389427271491273974265633866837943588490588629199144766782384879952530303961090264857895759046229396337242775529682067788121 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (117604325403811152629916471739103443913322796318167584099031096996475772883998641751344016798877943510031667391739884709023112199107527 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (262851632131458041929544287662874810641835670270247521180948655514802788143252773167908323475895935119000332775347738410054969814901798671608385835219894629853 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G033082P01AtanDown * q11EdgeS005G033082P01AtanH0) + ((q11EdgeS005G033082P01AtanDown * q11EdgeS005G033082P01AtanP6) / (13 : Rat))) = N3.frac (262851632131458041929544287662874810641835670270247521180948655514802788143252773167908323475895935119000332775347738410054969814901798671608385835219894629853) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((2570511181 : Int) * 1099511627776 - (20564089447 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G033082P01AtanUp - q11EdgeS005G033082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt47 : ((262851632131458041929544287662874810641835670270247521180948655514802788143252773167908323475895935119000332775347738410054969814901798671608385835219894629853 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 520 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (262851632144241602243088275850382451297838686292288030575161712377571035892918670438375263690288588611045332397247229692997129935658658132015071363549152900573 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G033082P01AtanDown * q11EdgeS005G033082P01AtanH0) + ((q11EdgeS005G033082P01AtanDown * q11EdgeS005G033082P01AtanP6) / (13 : Rat))) + (q11EdgeS005G033082P01AtanUp - q11EdgeS005G033082P01AtanDown)) = N3.frac (262851632144241602243088275850382451297838686292288030575161712377571035892918670438375263690288588611045332397247229692997129935658658132015071363549152900573) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G033082P01AtanSeries.lo = N3.frac (262851632131458041929470196937870409615678822893051886011283262153122342565270383576800543738979015974696986044764445305643649864445002544241701274534456887843) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c4a76c35080dbe51
  have hBridge52 : q11EdgeS005G033082P01AtanSeries.hi = N3.frac (262851632144241602243088275850382451297838686292288030575161712377571035892918670438375263690288588611045332397247229692997129935658658132015071363549152900573) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_987850d74e92502a
  have hInt53 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt54 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (262851632131458041929470196937870409615678822893051886011283262153122342565270383576800543738979015974696986044764445305643649864445002544241701274534456887843 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (262851632131458041929470196937870409615678822893051886011283262153122342565270383576800543738979015974696986044764445305643649864445002544241701274534456887843 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G033082P01AtanDown * q11EdgeS005G033082P01AtanH0) - ((q11EdgeS005G033082P01AtanDown * q11EdgeS005G033082P01AtanP6) / (13 : Rat))) = q11EdgeS005G033082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt58 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (262851632144241602243088275850382451297838686292288030575161712377571035892918670438375263690288588611045332397247229692997129935658658132015071363549152900573 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (262851632144241602243088275850382451297838686292288030575161712377571035892918670438375263690288588611045332397247229692997129935658658132015071363549152900573 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G033082P01AtanDown * q11EdgeS005G033082P01AtanH0) + ((q11EdgeS005G033082P01AtanDown * q11EdgeS005G033082P01AtanP6) / (13 : Rat))) + (q11EdgeS005G033082P01AtanUp - q11EdgeS005G033082P01AtanDown)) = q11EdgeS005G033082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_a318cefaed4a1552 : q11EdgeS005G033082P01AtanShifted.lo = N3.frac (887650768950899295730674217293386252119237587021131117902576840573738055821735258678317977146572268397302422378810024793327114625299336019014007066391195079295147203426890419) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G033082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c2c7e2a7de42b2f6 : q11EdgeS005G033082P01AtanShifted.hi = N3.frac (887650768952118431046347449574272851190128519608311760714946913796994368302030769046117461363197126624371255464512645546488496753899238424238270959465623241005528265259896141) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G033082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082P01AtanShifted_exact : atanS q11EdgeS005G033082P01AtanReduced = q11EdgeS005G033082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G033082P01AtanReduced q11EdgeS005G033082P01AtanRatio q11EdgeS005G033082P01AtanIndex q11EdgeS005G033082P01AtanSeries q11EdgeS005G033082P01AtanShifted
    q11EdgeS005G033082P01AtanIndex_exact q11EdgeS005G033082P01AtanRatio_exact q11EdgeS005G033082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G033082P01AtanSeries.lo = N3.frac (262851632131458041929470196937870409615678822893051886011283262153122342565270383576800543738979015974696986044764445305643649864445002544241701274534456887843) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c4a76c35080dbe51
  have hBridge9 : q11EdgeS005G033082P01AtanSeries.hi = N3.frac (262851632144241602243088275850382451297838686292288030575161712377571035892918670438375263690288588611045332397247229692997129935658658132015071363549152900573) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_987850d74e92502a
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt12 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt13 : ((643501108793284386802 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (262851632131458041929470196937870409615678822893051886011283262153122342565270383576800543738979015974696986044764445305643649864445002544241701274534456887843 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) = (887650768950899295730674217293386252119237587021131117902576840573738055821735258678317977146572268397302422378810024793327114625299336019014007066391195079295147203426890419 : Int) * 1000000000000000000000 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G033082P01AtanSeries.lo) = N3.frac (887650768950899295730674217293386252119237587021131117902576840573738055821735258678317977146572268397302422378810024793327114625299336019014007066391195079295147203426890419) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt17 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt18 : ((643501108793284386803 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (262851632144241602243088275850382451297838686292288030575161712377571035892918670438375263690288588611045332397247229692997129935658658132015071363549152900573 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) = (887650768952118431046347449574272851190128519608311760714946913796994368302030769046117461363197126624371255464512645546488496753899238424238270959465623241005528265259896141 : Int) * 1000000000000000000000 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G033082P01AtanSeries.hi) = N3.frac (887650768952118431046347449574272851190128519608311760714946913796994368302030769046117461363197126624371255464512645546488496753899238424238270959465623241005528265259896141) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G033082P01AtanShifted.lo = N3.frac (887650768950899295730674217293386252119237587021131117902576840573738055821735258678317977146572268397302422378810024793327114625299336019014007066391195079295147203426890419) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a318cefaed4a1552
  have hBridge21 : q11EdgeS005G033082P01AtanShifted.hi = N3.frac (887650768952118431046347449574272851190128519608311760714946913796994368302030769046117461363197126624371255464512645546488496753899238424238270959465623241005528265259896141) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c2c7e2a7de42b2f6
  have hInt22 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt23 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt24 : (887650768950899295730674217293386252119237587021131117902576840573738055821735258678317977146572268397302422378810024793327114625299336019014007066391195079295147203426890419 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) = (887650768950899295730674217293386252119237587021131117902576840573738055821735258678317977146572268397302422378810024793327114625299336019014007066391195079295147203426890419 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G033082P01AtanSeries.lo) = q11EdgeS005G033082P01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt27 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt28 : (887650768952118431046347449574272851190128519608311760714946913796994368302030769046117461363197126624371255464512645546488496753899238424238270959465623241005528265259896141 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) = (887650768952118431046347449574272851190128519608311760714946913796994368302030769046117461363197126624371255464512645546488496753899238424238270959465623241005528265259896141 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G033082P01AtanSeries.hi) = q11EdgeS005G033082P01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G033082P01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_34117a18c15fd404 : q11EdgeS005G033082P01AtanPositive.lo = N3.frac (1217928592726108562587558789322581553985274463476408835456669661355061736623851199372846715700428996238053910535292181218077795560621861158225708311317553499311282619480650419) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G033082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_eb1026b14282cf73 : q11EdgeS005G033082P01AtanPositive.hi = N3.frac (1217928592727327697909934288873135503535017401967843987533203309167591224260613748816823033865192425616246239135032090733005618174972942808841344537169682003298353841552903501) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G033082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082P01AtanPositive_exact : atanP q11EdgeS005G033082P01AtanMagnitude = q11EdgeS005G033082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G033082P01AtanMagnitude q11EdgeS005G033082P01AtanReduced q11EdgeS005G033082P01AtanShifted q11EdgeS005G033082P01AtanPositive
    q11EdgeS005G033082P01AtanReduced_exact q11EdgeS005G033082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G033082P01AtanMagnitude = N3.frac (45637533840701247103033) (35580804988975000000000) := by simp only [q11EdgeS005G033082P01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (35580804988975000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 35580804988975000000000 < (45637533840701247103033 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G033082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G033082P01AtanShifted.lo = N3.frac (887650768950899295730674217293386252119237587021131117902576840573738055821735258678317977146572268397302422378810024793327114625299336019014007066391195079295147203426890419) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a318cefaed4a1552
  have hBridge24 : q11EdgeS005G033082P01AtanShifted.hi = N3.frac (887650768952118431046347449574272851190128519608311760714946913796994368302030769046117461363197126624371255464512645546488496753899238424238270959465623241005528265259896141) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c2c7e2a7de42b2f6
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt32 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt33 : ((157079632679489661923 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) - (887650768952118431046347449574272851190128519608311760714946913796994368302030769046117461363197126624371255464512645546488496753899238424238270959465623241005528265259896141 : Int) * 100000000000000000000) * (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) = (1217928592726108562587558789322581553985274463476408835456669661355061736623851199372846715700428996238053910535292181218077795560621861158225708311317553499311282619480650419 : Int) * 100000000000000000000 * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G033082P01AtanShifted.hi) = N3.frac (1217928592726108562587558789322581553985274463476408835456669661355061736623851199372846715700428996238053910535292181218077795560621861158225708311317553499311282619480650419) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt42 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt43 : ((314159265358979323847 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) - (887650768950899295730674217293386252119237587021131117902576840573738055821735258678317977146572268397302422378810024793327114625299336019014007066391195079295147203426890419 : Int) * 200000000000000000000) * (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) = (1217928592727327697909934288873135503535017401967843987533203309167591224260613748816823033865192425616246239135032090733005618174972942808841344537169682003298353841552903501 : Int) * 200000000000000000000 * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G033082P01AtanShifted.lo) = N3.frac (1217928592727327697909934288873135503535017401967843987533203309167591224260613748816823033865192425616246239135032090733005618174972942808841344537169682003298353841552903501) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G033082P01AtanPositive.lo = N3.frac (1217928592726108562587558789322581553985274463476408835456669661355061736623851199372846715700428996238053910535292181218077795560621861158225708311317553499311282619480650419) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_34117a18c15fd404
  have hBridge46 : q11EdgeS005G033082P01AtanPositive.hi = N3.frac (1217928592727327697909934288873135503535017401967843987533203309167591224260613748816823033865192425616246239135032090733005618174972942808841344537169682003298353841552903501) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eb1026b14282cf73
  have hInt47 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt48 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt49 : (1217928592726108562587558789322581553985274463476408835456669661355061736623851199372846715700428996238053910535292181218077795560621861158225708311317553499311282619480650419 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) = (1217928592726108562587558789322581553985274463476408835456669661355061736623851199372846715700428996238053910535292181218077795560621861158225708311317553499311282619480650419 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G033082P01AtanShifted.hi) = q11EdgeS005G033082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt52 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt53 : (1217928592727327697909934288873135503535017401967843987533203309167591224260613748816823033865192425616246239135032090733005618174972942808841344537169682003298353841552903501 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) = (1217928592727327697909934288873135503535017401967843987533203309167591224260613748816823033865192425616246239135032090733005618174972942808841344537169682003298353841552903501 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G033082P01AtanShifted.lo) = q11EdgeS005G033082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G033082P01AtanValue_exact : atanI q11EdgeS005G033082P01AtanArgument = q11EdgeS005G033082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G033082P01AtanArgument q11EdgeS005G033082P01AtanMagnitude q11EdgeS005G033082P01AtanPositive q11EdgeS005G033082P01AtanValue
    q11EdgeS005G033082P01AtanMagnitude_exact q11EdgeS005G033082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G033082P01AtanArgument = N3.frac (-45637533840701247103033) (35580804988975000000000) := by simp only [q11EdgeS005G033082P01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (35580804988975000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-45637533840701247103033 : Int) * 1 < (0 : Int) * 35580804988975000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G033082P01AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G033082P01AtanPositive.lo = N3.frac (1217928592726108562587558789322581553985274463476408835456669661355061736623851199372846715700428996238053910535292181218077795560621861158225708311317553499311282619480650419) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_34117a18c15fd404
  have hBridge10 : q11EdgeS005G033082P01AtanPositive.hi = N3.frac (1217928592727327697909934288873135503535017401967843987533203309167591224260613748816823033865192425616246239135032090733005618174972942808841344537169682003298353841552903501) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eb1026b14282cf73
  have hBridge11 : (-q11EdgeS005G033082P01AtanPositive.hi) = N3.frac (-1217928592727327697909934288873135503535017401967843987533203309167591224260613748816823033865192425616246239135032090733005618174972942808841344537169682003298353841552903501) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (1217928592727327697909934288873135503535017401967843987533203309167591224260613748816823033865192425616246239135032090733005618174972942808841344537169682003298353841552903501) (((390529632568359375 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((390529632568359375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt13 : (-999010182394 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) ≤ (-1217928592727327697909934288873135503535017401967843987533203309167591224260613748816823033865192425616246239135032090733005618174972942808841344537169682003298353841552903501 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 186204669410488628314217868998689802013021448882217917700817973712935487695270281398029805122922357489018859960899367925505986236392902455235962813730334692944283996440756224 rfl
  have hInt14 : (-1217928592727327697909934288873135503535017401967843987533203309167591224260613748816823033865192425616246239135032090733005618174972942808841344537169682003298353841552903501 : Int) * 1099511627776 < ((-999010182394 : Int)+1) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1154248784522981467456183311852212050819693468972417113592589841522431301932443948826669297684535394864269237189336481152768480319147166000102069234119137307055716003559243775 rfl
  have hBridge15 : (rdn (-q11EdgeS005G033082P01AtanPositive.hi)) = N3.frac (-999010182394) 1099511627776 := root129_rdn_cert (-999010182394 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G033082P01AtanPositive.lo) = N3.frac (-1217928592726108562587558789322581553985274463476408835456669661355061736623851199372846715700428996238053910535292181218077795560621861158225708311317553499311282619480650419) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (1217928592726108562587558789322581553985274463476408835456669661355061736623851199372846715700428996238053910535292181218077795560621861158225708311317553499311282619480650419) (((390529632568359375 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((390529632568359375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt18 : ((-999010182392 : Int)-1) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) < (-1217928592726108562587558789322581553985274463476408835456669661355061736623851199372846715700428996238053910535292181218077795560621861158225708311317553499311282619480650419 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 186204678261322558474546160091428532259616425043200524396808797973626856009641354507645903887731340231637443799904332703773203295535933204444914859033248132452850070093561855 rfl
  have hInt19 : (-1217928592726108562587558789322581553985274463476408835456669661355061736623851199372846715700428996238053910535292181218077795560621861158225708311317553499311282619480650419 : Int) * 1099511627776 ≤ (-999010182392 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1154248775672147537295855020759473320573098492811434506896599017261739933618072875717053198919726412121650653350331516374501263260004135250893117188816223867547149929906438144 rfl
  have hBridge20 : (rup (-q11EdgeS005G033082P01AtanPositive.lo)) = N3.frac (-999010182392) 1099511627776 := root129_rup_cert (-999010182392 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G033082P01AtanValue.lo = N3.frac (-499505091197) (549755813888) := by simp only [q11EdgeS005G033082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G033082P01AtanValue.hi = N3.frac (-124876272799) (137438953472) := by simp only [q11EdgeS005G033082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-999010182394 : Int) * 549755813888 = (-499505091197 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G033082P01AtanPositive.hi)) = q11EdgeS005G033082P01AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-999010182392 : Int) * 137438953472 = (-124876272799 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G033082P01AtanPositive.lo)) = q11EdgeS005G033082P01AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G033082P01 : EV := ⟨⟨((105006050571 : Rat) / 274877906944), ((420024202691 : Rat) / 1099511627776)⟩, ⟨((-1182200674661 : Rat) / 2199023255552), ((-295550168225 : Rat) / 549755813888)⟩, ⟨((-499505091197 : Rat) / 549755813888), ((-124876272799 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS005G033082P01AtU_exact : edge q11EdgeS005G033082P01U q11EdgeS005G033082Y = q11EdgeS005G033082P01 := by
  refine q11Edge082_exact q11EdgeS005G033082P01U q11EdgeS005G033082Y q11EdgeS005G033082P01LogArgument q11EdgeS005G033082P01AtanArgument q11EdgeS005G033082P01LogValue q11EdgeS005G033082P01AtanValue q11EdgeS005G033082P01
    q11EdgeS005G033082P01LogArgument_exact q11EdgeS005G033082P01AtanArgument_exact q11EdgeS005G033082P01LogValue_exact q11EdgeS005G033082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G033082P01U = N3.frac (-45637533840701247103033) (99065182484198871102500) := by simp only [q11EdgeS005G033082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (-45637533840701247103033 : Int) * 1 < (0 : Int) * 99065182484198871102500 := by decide +kernel
  have hBridge19 : q11EdgeS005G033082P01U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (39626072993679548441 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 39626072993679548441 ≤ (14232321995590000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G033082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G033082P01LogValue.lo = N3.frac (-1182200674661) (1099511627776) := by simp only [q11EdgeS005G033082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G033082P01LogValue.hi = N3.frac (-295550168225) (274877906944) := by simp only [q11EdgeS005G033082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-1182200674661 : Int) * (2199023255552 : Int) = (-1182200674661 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082P01LogValue.lo) = N3.frac (-1182200674661) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-295550168225 : Int) * (549755813888 : Int) = (-295550168225 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082P01LogValue.hi) = N3.frac (-295550168225) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G033082P01AtanValue.lo = N3.frac (-499505091197) (549755813888) := by simp only [q11EdgeS005G033082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G033082P01AtanValue.hi = N3.frac (-124876272799) (137438953472) := by simp only [q11EdgeS005G033082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-295550168225 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-845305982113 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082P01LogValue.hi) - (1 : Rat)) = N3.frac (-845305982113) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (99065182484198871102500 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (54461660024563992082605691371520000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-45637533840701247103033 : Int) * (-845305982113 : Int) * (54461660024563992082605691371520000 : Int) = (38577680364429240575053206166048729 : Int) * 99065182484198871102500 * 549755813888 := by decide +kernel
  have hBridge47 : (q11EdgeS005G033082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082P01LogValue.hi) - (1 : Rat))) = N3.frac (38577680364429240575053206166048729) (54461660024563992082605691371520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (39626072993679548441 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (170192687576762475258142785536 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (14232321995590000000 : Int) * (-499505091197 : Int) * (170192687576762475258142785536 : Int) = (-55539978877751968607978359375 : Int) * 39626072993679548441 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G033082Y * q11EdgeS005G033082P01AtanValue.lo) = N3.frac (-55539978877751968607978359375) (170192687576762475258142785536) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (54461660024563992082605691371520000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (170192687576762475258142785536 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (54461660024563992082605691371520000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((38577680364429240575053206166048729 : Int) * 170192687576762475258142785536 + (-55539978877751968607978359375 : Int) * 54461660024563992082605691371520000) * (54461660024563992082605691371520000 : Int) = (20804887123548610620500131166048729 : Int) * 54461660024563992082605691371520000 * 170192687576762475258142785536 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G033082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G033082Y * q11EdgeS005G033082P01AtanValue.lo)) = N3.frac (20804887123548610620500131166048729) (54461660024563992082605691371520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-1182200674661 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-3381223930213 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082P01LogValue.lo) - (1 : Rat)) = N3.frac (-3381223930213) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (99065182484198871102500 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (217846640098255968330422765486080000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-45637533840701247103033 : Int) * (-3381223930213 : Int) * (217846640098255968330422765486080000 : Int) = (154310721538084659393687720812636029 : Int) * 99065182484198871102500 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G033082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082P01LogValue.lo) - (1 : Rat))) = N3.frac (154310721538084659393687720812636029) (217846640098255968330422765486080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (39626072993679548441 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (42548171894190618814535696384 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (14232321995590000000 : Int) * (-124876272799 : Int) * (42548171894190618814535696384 : Int) = (-13884994719410194648096953125 : Int) * 39626072993679548441 * 137438953472 := by decide +kernel
  have hBridge72 : (q11EdgeS005G033082Y * q11EdgeS005G033082P01AtanValue.hi) = N3.frac (-13884994719410194648096953125) (42548171894190618814535696384) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (217846640098255968330422765486080000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (42548171894190618814535696384 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (16757433853711997563878674268160000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((154310721538084659393687720812636029 : Int) * 42548171894190618814535696384 + (-13884994719410194648096953125 : Int) * 217846640098255968330422765486080000) * (16757433853711997563878674268160000 : Int) = (6401503736515727907340870831741233 : Int) * 217846640098255968330422765486080000 * 42548171894190618814535696384 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G033082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G033082Y * q11EdgeS005G033082P01AtanValue.hi)) = N3.frac (6401503736515727907340870831741233) (16757433853711997563878674268160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (54461660024563992082605691371520000 : Nat) := by decide +kernel
  have hInt79 : (420024202284 : Int) * 54461660024563992082605691371520000 ≤ (20804887123548610620500131166048729 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (20804887123548610620500131166048729 : Int) * 1099511627776 < ((420024202284 : Int)+1) * 54461660024563992082605691371520000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G033082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G033082Y * q11EdgeS005G033082P01AtanValue.lo))) = N3.frac (420024202284) 1099511627776 := root129_rdn_cert (420024202284 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (16757433853711997563878674268160000 : Nat) := by decide +kernel
  have hInt83 : ((420024202691 : Int)-1) * 16757433853711997563878674268160000 < (6401503736515727907340870831741233 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (6401503736515727907340870831741233 : Int) * 1099511627776 ≤ (420024202691 : Int) * 16757433853711997563878674268160000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G033082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G033082Y * q11EdgeS005G033082P01AtanValue.hi))) = N3.frac (420024202691) 1099511627776 := root129_rup_cert (420024202691 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G033082P01.g.lo = N3.frac (105006050571) (274877906944) := by simp only [q11EdgeS005G033082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (420024202284 : Int) * 274877906944 = (105006050571 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G033082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G033082Y * q11EdgeS005G033082P01AtanValue.lo))) = q11EdgeS005G033082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G033082P01.g.hi = N3.frac (420024202691) (1099511627776) := by simp only [q11EdgeS005G033082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (420024202691 : Int) * 1099511627776 = (420024202691 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G033082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G033082Y * q11EdgeS005G033082P01AtanValue.hi))) = q11EdgeS005G033082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G033082P01.l.lo = N3.frac (-1182200674661) (2199023255552) := by simp only [q11EdgeS005G033082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-1182200674661 : Int) * 2199023255552 = (-1182200674661 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082P01LogValue.lo) = q11EdgeS005G033082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G033082P01.l.hi = N3.frac (-295550168225) (549755813888) := by simp only [q11EdgeS005G033082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-295550168225 : Int) * 549755813888 = (-295550168225 : Int) * 549755813888 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082P01LogValue.hi) = q11EdgeS005G033082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G033082P01.a.lo = N3.frac (-499505091197) (549755813888) := by simp only [q11EdgeS005G033082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-499505091197 : Int) * 549755813888 = (-499505091197 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G033082P01AtanValue.lo = q11EdgeS005G033082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G033082P01.a.hi = N3.frac (-124876272799) (137438953472) := by simp only [q11EdgeS005G033082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-124876272799 : Int) * 137438953472 = (-124876272799 : Int) * 137438953472 := by decide +kernel
  have hBridge115 : q11EdgeS005G033082P01AtanValue.hi = q11EdgeS005G033082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G033082P01_exact : edge (q11EdgeS005G033082X - pinnedEdge 1) q11EdgeS005G033082Y = q11EdgeS005G033082P01 := by
  rw [q11EdgeS005G033082P01U_exact]
  exact q11EdgeS005G033082P01AtU_exact

end Li2Lean.P0.Q11Data
end
