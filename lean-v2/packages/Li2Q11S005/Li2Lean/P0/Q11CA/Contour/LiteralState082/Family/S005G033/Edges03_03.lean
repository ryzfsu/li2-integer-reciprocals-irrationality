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

def q11EdgeS005G033082P03U : Rat := ((-35201914730875482439329 : Rat) / 49532591242099435551250)
def q11EdgeS005G033082P03LogArgument : Rat := ((1555673221635695351722397838583913456165970241 : Rat) / 2453477595156905703593988271733852391376562500)
def q11EdgeS005G033082P03AtanArgument : Rat := ((-35201914730875482439329 : Rat) / 17790402494487500000000)
theorem q11EdgeS005G033082P03U_exact : q11EdgeS005G033082X - pinnedEdge 3 = q11EdgeS005G033082P03U := by
  have hBridge1 : q11EdgeS005G033082X = N3.frac (-16976180818253340879191) (198130364968397742205000) := by simp only [q11EdgeS005G033082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (198130364968397742205000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (49532591242099435551250 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-16976180818253340879191 : Int) * 32 - (20 : Int) * 198130364968397742205000) * (49532591242099435551250 : Int) = (-35201914730875482439329 : Int) * 198130364968397742205000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G033082X - pinnedEdge 3) = N3.frac (-35201914730875482439329) (49532591242099435551250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G033082P03U = N3.frac (-35201914730875482439329) (49532591242099435551250) := by simp only [q11EdgeS005G033082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (49532591242099435551250 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (49532591242099435551250 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-35201914730875482439329 : Int) * 49532591242099435551250 = (-35201914730875482439329 : Int) * 49532591242099435551250 := by decide +kernel
  have hBridge12 : (q11EdgeS005G033082X - pinnedEdge 3) = q11EdgeS005G033082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G033082P03LogArgument_exact : q11EdgeS005G033082P03U ^ 2 + q11EdgeS005G033082Y ^ 2 = q11EdgeS005G033082P03LogArgument := by
  have hBridge1 : q11EdgeS005G033082P03U = N3.frac (-35201914730875482439329) (49532591242099435551250) := by simp only [q11EdgeS005G033082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (49532591242099435551250 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (49532591242099435551250 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2453477595156905703593988271733852391376562500 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-35201914730875482439329 : Int) * (-35201914730875482439329 : Int) * (2453477595156905703593988271733852391376562500 : Int) = (1239174800719828289254510182333913456165970241 : Int) * 49532591242099435551250 * 49532591242099435551250 := by decide +kernel
  have hBridge6 : (q11EdgeS005G033082P03U * q11EdgeS005G033082P03U) = N3.frac (1239174800719828289254510182333913456165970241) (2453477595156905703593988271733852391376562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P03U ^ 2) = (q11EdgeS005G033082P03U * q11EdgeS005G033082P03U) := pow_two q11EdgeS005G033082P03U
  have hBridge8 : (q11EdgeS005G033082P03U ^ 2) = N3.frac (1239174800719828289254510182333913456165970241) (2453477595156905703593988271733852391376562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082Y = N3.frac (14232321995590000000) (39626072993679548441) := by simp only [q11EdgeS005G033082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (39626072993679548441 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (39626072993679548441 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1570225660900419650300152493909665530481 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (14232321995590000000 : Int) * (14232321995590000000 : Int) * (1570225660900419650300152493909665530481 : Int) = (202558989386154919979448100000000000000 : Int) * 39626072993679548441 * 39626072993679548441 := by decide +kernel
  have hBridge14 : (q11EdgeS005G033082Y * q11EdgeS005G033082Y) = N3.frac (202558989386154919979448100000000000000) (1570225660900419650300152493909665530481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G033082Y ^ 2) = (q11EdgeS005G033082Y * q11EdgeS005G033082Y) := pow_two q11EdgeS005G033082Y
  have hBridge16 : (q11EdgeS005G033082Y ^ 2) = N3.frac (202558989386154919979448100000000000000) (1570225660900419650300152493909665530481) := hBridge15.trans hBridge14
  have hInt17 : (2453477595156905703593988271733852391376562500 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1570225660900419650300152493909665530481 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2453477595156905703593988271733852391376562500 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((1239174800719828289254510182333913456165970241 : Int) * 1570225660900419650300152493909665530481 + (202558989386154919979448100000000000000 : Int) * 2453477595156905703593988271733852391376562500) * (2453477595156905703593988271733852391376562500 : Int) = (1555673221635695351722397838583913456165970241 : Int) * 2453477595156905703593988271733852391376562500 * 1570225660900419650300152493909665530481 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G033082P03U ^ 2) + (q11EdgeS005G033082Y ^ 2)) = N3.frac (1555673221635695351722397838583913456165970241) (2453477595156905703593988271733852391376562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G033082P03LogArgument = N3.frac (1555673221635695351722397838583913456165970241) (2453477595156905703593988271733852391376562500) := by simp only [q11EdgeS005G033082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2453477595156905703593988271733852391376562500 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2453477595156905703593988271733852391376562500 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1555673221635695351722397838583913456165970241 : Int) * 2453477595156905703593988271733852391376562500 = (1555673221635695351722397838583913456165970241 : Int) * 2453477595156905703593988271733852391376562500 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G033082P03U ^ 2) + (q11EdgeS005G033082Y ^ 2)) = q11EdgeS005G033082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G033082P03AtanArgument_exact : q11EdgeS005G033082P03U / q11EdgeS005G033082Y = q11EdgeS005G033082P03AtanArgument := by
  have hBridge1 : q11EdgeS005G033082P03U = N3.frac (-35201914730875482439329) (49532591242099435551250) := by simp only [q11EdgeS005G033082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G033082Y = N3.frac (14232321995590000000) (39626072993679548441) := by simp only [q11EdgeS005G033082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (49532591242099435551250 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (39626072993679548441 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (17790402494487500000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (14232321995590000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-35201914730875482439329 : Int) * 39626072993679548441 * (17790402494487500000000 : Int) = (-35201914730875482439329 : Int) * 49532591242099435551250 * (14232321995590000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G033082P03U / q11EdgeS005G033082Y) = N3.frac (-35201914730875482439329) (17790402494487500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G033082P03AtanArgument = N3.frac (-35201914730875482439329) (17790402494487500000000) := by simp only [q11EdgeS005G033082P03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (17790402494487500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (17790402494487500000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-35201914730875482439329 : Int) * 17790402494487500000000 = (-35201914730875482439329 : Int) * 17790402494487500000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G033082P03U / q11EdgeS005G033082Y) = q11EdgeS005G033082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G033082P03LogK : Int := -1
def q11EdgeS005G033082P03LogDown : Rat := ((1394331702547 : Rat) / 1099511627776)
def q11EdgeS005G033082P03LogUp : Rat := ((348582925637 : Rat) / 274877906944)
def q11EdgeS005G033082P03LogY : Rat := ((294820074771 : Rat) / 2493843330323)
theorem q11EdgeS005G033082P03LogK_exact : logRed q11EdgeS005G033082P03LogArgument = q11EdgeS005G033082P03LogK := by
  have hBridge1 : q11EdgeS005G033082P03LogArgument = N3.frac (1555673221635695351722397838583913456165970241) (2453477595156905703593988271733852391376562500) := by simp only [q11EdgeS005G033082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2453477595156905703593988271733852391376562500 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-166396964100483027986072848651180915978151639 : Int) * 1555673221635695351722397838583913456165970241 + (105507098056888068288044391692347552459196166 : Int) * 2453477595156905703593988271733852391376562500 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G033082P03LogArgument.num = (1555673221635695351722397838583913456165970241 : Int) ∧ q11EdgeS005G033082P03LogArgument.den = (2453477595156905703593988271733852391376562500 : Nat) := N3.canonical hInt2 (-166396964100483027986072848651180915978151639) (105507098056888068288044391692347552459196166) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 150 ≤ 1555673221635695351722397838583913456165970241 := by decide +kernel
  have hInt6 : (1555673221635695351722397838583913456165970241 : Nat) < 2 ^ (150 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 1555673221635695351722397838583913456165970241 = 150 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 150 ≤ 2453477595156905703593988271733852391376562500 := by decide +kernel
  have hInt9 : (2453477595156905703593988271733852391376562500 : Nat) < 2 ^ (150 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 2453477595156905703593988271733852391376562500 = 150 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (2453477595156905703593988271733852391376562500 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2453477595156905703593988271733852391376562500 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1555673221635695351722397838583913456165970241 : Int) * 1 * (2453477595156905703593988271733852391376562500 : Int) = (1555673221635695351722397838583913456165970241 : Int) * 2453477595156905703593988271733852391376562500 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G033082P03LogArgument / pow2z (0 : Int)) = N3.frac (1555673221635695351722397838583913456165970241) (2453477595156905703593988271733852391376562500) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (2453477595156905703593988271733852391376562500 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (1555673221635695351722397838583913456165970241 : Int) * 3 ≤ (4 : Int) * 2453477595156905703593988271733852391376562500 := by decide +kernel
  have hBridge42 : (q11EdgeS005G033082P03LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (2453477595156905703593988271733852391376562500 : Int) := by decide +kernel
  have hInt44 : 0 < (3 : Int) := by decide +kernel
  have hInt45 : (1555673221635695351722397838583913456165970241 : Int) * 3 < (2 : Int) * 2453477595156905703593988271733852391376562500 := by decide +kernel
  have hBridge46 : (q11EdgeS005G033082P03LogArgument / pow2z (0 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (150 : Int) - 150 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G033082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G033082P03LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1555673221635695351722397838583913456165970241 : Int) - (Nat.log2 2453477595156905703593988271733852391376562500 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS005G033082P03LogArgument 0 he hBridge42 hBridge46
theorem q11EdgeS005G033082P03LogDown_exact : rdn (q11EdgeS005G033082P03LogArgument / pow2z q11EdgeS005G033082P03LogK) = q11EdgeS005G033082P03LogDown := by
  have hInt1 : (-1 : Int) < 0 := by decide +kernel
  have hInt2 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge3 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge3]
  have hBridge6 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge5
  have hBridge7 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS005G033082P03LogK = pow2z (-1 : Int) := by simp only [q11EdgeS005G033082P03LogK]
  have hBridge9 : pow2z q11EdgeS005G033082P03LogK = N3.frac (1) (2) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS005G033082P03LogArgument = N3.frac (1555673221635695351722397838583913456165970241) (2453477595156905703593988271733852391376562500) := by simp only [q11EdgeS005G033082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (2453477595156905703593988271733852391376562500 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1226738797578452851796994135866926195688281250 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1555673221635695351722397838583913456165970241 : Int) * 2 * (1226738797578452851796994135866926195688281250 : Int) = (1555673221635695351722397838583913456165970241 : Int) * 2453477595156905703593988271733852391376562500 * (1 : Int) := by decide +kernel
  have hBridge16 : (q11EdgeS005G033082P03LogArgument / pow2z q11EdgeS005G033082P03LogK) = N3.frac (1555673221635695351722397838583913456165970241) (1226738797578452851796994135866926195688281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (1226738797578452851796994135866926195688281250 : Nat) := by decide +kernel
  have hInt18 : (1394331702547 : Int) * 1226738797578452851796994135866926195688281250 ≤ (1555673221635695351722397838583913456165970241 : Int) * 1099511627776 := by decide +kernel
  have hInt19 : (1555673221635695351722397838583913456165970241 : Int) * 1099511627776 < ((1394331702547 : Int)+1) * 1226738797578452851796994135866926195688281250 := by decide +kernel
  have hBridge20 : (rdn (q11EdgeS005G033082P03LogArgument / pow2z q11EdgeS005G033082P03LogK)) = N3.frac (1394331702547) 1099511627776 := root129_rdn_cert (1394331702547 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G033082P03LogDown = N3.frac (1394331702547) (1099511627776) := by simp only [q11EdgeS005G033082P03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1394331702547 : Int) * 1099511627776 = (1394331702547 : Int) * 1099511627776 := by decide +kernel
  have hBridge25 : (rdn (q11EdgeS005G033082P03LogArgument / pow2z q11EdgeS005G033082P03LogK)) = q11EdgeS005G033082P03LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS005G033082P03LogUp_exact : rup (q11EdgeS005G033082P03LogArgument / pow2z q11EdgeS005G033082P03LogK) = q11EdgeS005G033082P03LogUp := by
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
  have hBridge15 : pow2z q11EdgeS005G033082P03LogK = pow2z (-1 : Int) := by simp only [q11EdgeS005G033082P03LogK]
  have hBridge16 : pow2z q11EdgeS005G033082P03LogK = N3.frac (1) (2) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS005G033082P03LogArgument = N3.frac (1555673221635695351722397838583913456165970241) (2453477595156905703593988271733852391376562500) := by simp only [q11EdgeS005G033082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt18 : (2453477595156905703593988271733852391376562500 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1226738797578452851796994135866926195688281250 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1555673221635695351722397838583913456165970241 : Int) * 2 * (1226738797578452851796994135866926195688281250 : Int) = (1555673221635695351722397838583913456165970241 : Int) * 2453477595156905703593988271733852391376562500 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G033082P03LogArgument / pow2z q11EdgeS005G033082P03LogK) = N3.frac (1555673221635695351722397838583913456165970241) (1226738797578452851796994135866926195688281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (1226738797578452851796994135866926195688281250 : Nat) := by decide +kernel
  have hInt25 : ((1394331702548 : Int)-1) * 1226738797578452851796994135866926195688281250 < (1555673221635695351722397838583913456165970241 : Int) * 1099511627776 := by decide +kernel
  have hInt26 : (1555673221635695351722397838583913456165970241 : Int) * 1099511627776 ≤ (1394331702548 : Int) * 1226738797578452851796994135866926195688281250 := by decide +kernel
  have hBridge27 : (rup (q11EdgeS005G033082P03LogArgument / pow2z q11EdgeS005G033082P03LogK)) = N3.frac (1394331702548) 1099511627776 := root129_rup_cert (1394331702548 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS005G033082P03LogUp = N3.frac (348582925637) (274877906944) := by simp only [q11EdgeS005G033082P03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt29 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1394331702548 : Int) * 274877906944 = (348582925637 : Int) * 1099511627776 := by decide +kernel
  have hBridge32 : (rup (q11EdgeS005G033082P03LogArgument / pow2z q11EdgeS005G033082P03LogK)) = q11EdgeS005G033082P03LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS005G033082P03LogY_exact : logCoordinate q11EdgeS005G033082P03LogDown = q11EdgeS005G033082P03LogY := by
  have hBridge1 : q11EdgeS005G033082P03LogDown = N3.frac (1394331702547) (1099511627776) := by simp only [q11EdgeS005G033082P03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1394331702547 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (294820074771 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G033082P03LogDown - (1 : Rat)) = N3.frac (294820074771) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1394331702547 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2493843330323 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G033082P03LogDown + (1 : Rat)) = N3.frac (2493843330323) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2493843330323 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2493843330323 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (294820074771 : Int) * 1099511627776 * (2493843330323 : Int) = (294820074771 : Int) * 1099511627776 * (2493843330323 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G033082P03LogDown - (1 : Rat)) / (q11EdgeS005G033082P03LogDown + (1 : Rat))) = N3.frac (294820074771) (2493843330323) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G033082P03LogDown = ((q11EdgeS005G033082P03LogDown - (1 : Rat)) / (q11EdgeS005G033082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G033082P03LogDown = N3.frac (294820074771) (2493843330323) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G033082P03LogY = N3.frac (294820074771) (2493843330323) := by simp only [q11EdgeS005G033082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2493843330323 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2493843330323 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (294820074771 : Int) * 2493843330323 = (294820074771 : Int) * 2493843330323 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G033082P03LogDown = q11EdgeS005G033082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G033082P03LogH0 : Rat := ((3599050606974178957780616157463377237403018386037592138611788497604046051527655327431859963018844661188649719935821399456920428 : Rat) / 3582221156556997536360560890242688958994772386209831134807925398797165600877957070774859251522237242745277686141332057247769865)
def q11EdgeS005G033082P03LogH1 : Rat := ((580867508780183503829237261304613504636256691945862133460329594413177759301051020474241776528754324929 : Rat) / 1727966490608368497777498846305543315075988870592701980525619655686691248186814503153896136606842883555)
def q11EdgeS005G033082P03LogH2 : Rat := ((18709701024375247663322099350226867573550324881639328600125003717878792216928 : Rat) / 92613805239553504417654547638329775727575275932833530931560529671083948166265)
def q11EdgeS005G033082P03LogH3 : Rat := ((430148165779392972257748243267196262361489920039335 : Rat) / 2978292797077372359099382105247030207822137115478557)
def q11EdgeS005G033082P03LogH4 : Rat := ((69194070006553430880449588 : Rat) / 615706201063454657437148571)
def q11EdgeS005G033082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G033082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G033082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G033082P03LogP1 : Rat := ((86918876487978030702441 : Rat) / 6219254556196511691284329)
def q11EdgeS005G033082P03LogP2 : Rat := ((7554891089932380120821882800864451235883358481 : Rat) / 38679127234771069598693274094117275426261520980241)
def q11EdgeS005G033082P03LogP3 : Rat := ((656662645525958272343203185927885304286753773913039927927314644752121 : Rat) / 240555338284554556928972851008648768123572145280087093328728648496321943289)
def q11EdgeS005G033082P03LogP4 : Rat := ((57076379380739666454585304146610237047367801695449894996205421662756319485476670275954627361 : Rat) / 1496074883643609088984847485978825381018172182331343706082787580681117963798107794938438213512418081)
def q11EdgeS005G033082P03LogP5 : Rat := ((4961014769775487066686211070493274242689818364215997265954585230741529180915216255390317025134579410316723228088201 : Rat) / 9304470536511681912624833481149841451934473730415145804695910126745884677605083300713920133823992838299422561406057291552649)
def q11EdgeS005G033082P03LogP6 : Rat := ((431205830029150325829668407933910979687978112627698622313069157206408268785102901173286621808970595730734613965993432242086371285533998641 : Rat) / 57866870777196479323949908203462341851130009008310103241405360665718437766740247042439261239022926844250442383949962728072124780586757934169332137521)
theorem q11EdgeS005G033082P03LogH6_exact : hsum (q11EdgeS005G033082P03LogY ^ 2) 6 0 = q11EdgeS005G033082P03LogH6 := by
  have hBridge1 : q11EdgeS005G033082P03LogY = N3.frac (294820074771) (2493843330323) := by simp only [q11EdgeS005G033082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2493843330323 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2493843330323 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6219254556196511691284329 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (294820074771 : Int) * (294820074771 : Int) * (6219254556196511691284329 : Int) = (86918876487978030702441 : Int) * 2493843330323 * 2493843330323 := by decide +kernel
  have hBridge6 : (q11EdgeS005G033082P03LogY * q11EdgeS005G033082P03LogY) = N3.frac (86918876487978030702441) (6219254556196511691284329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P03LogY ^ 2) = (q11EdgeS005G033082P03LogY * q11EdgeS005G033082P03LogY) := pow_two q11EdgeS005G033082P03LogY
  have hBridge8 : (q11EdgeS005G033082P03LogY ^ 2) = N3.frac (86918876487978030702441) (6219254556196511691284329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082P03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G033082P03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G033082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G033082P03LogH5_exact : hsum (q11EdgeS005G033082P03LogY ^ 2) 5 1 = q11EdgeS005G033082P03LogH5 := by
  have hBridge1 : q11EdgeS005G033082P03LogY = N3.frac (294820074771) (2493843330323) := by simp only [q11EdgeS005G033082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2493843330323 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2493843330323 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6219254556196511691284329 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (294820074771 : Int) * (294820074771 : Int) * (6219254556196511691284329 : Int) = (86918876487978030702441 : Int) * 2493843330323 * 2493843330323 := by decide +kernel
  have hBridge6 : (q11EdgeS005G033082P03LogY * q11EdgeS005G033082P03LogY) = N3.frac (86918876487978030702441) (6219254556196511691284329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P03LogY ^ 2) = (q11EdgeS005G033082P03LogY * q11EdgeS005G033082P03LogY) := pow_two q11EdgeS005G033082P03LogY
  have hBridge8 : (q11EdgeS005G033082P03LogY ^ 2) = N3.frac (86918876487978030702441) (6219254556196511691284329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082P03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G033082P03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G033082P03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G033082P03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6219254556196511691284329 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (86918876487978030702441 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6219254556196511691284329 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G033082P03LogY ^ 2) * q11EdgeS005G033082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G033082P03LogY ^ 2) * q11EdgeS005G033082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G033082P03LogY ^ 2) * q11EdgeS005G033082P03LogH6)) = q11EdgeS005G033082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G033082P03LogY ^ 2) 5 0 q11EdgeS005G033082P03LogH6 q11EdgeS005G033082P03LogH5 q11EdgeS005G033082P03LogH6_exact hBridge32
theorem q11EdgeS005G033082P03LogH4_exact : hsum (q11EdgeS005G033082P03LogY ^ 2) 4 2 = q11EdgeS005G033082P03LogH4 := by
  have hBridge1 : q11EdgeS005G033082P03LogY = N3.frac (294820074771) (2493843330323) := by simp only [q11EdgeS005G033082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2493843330323 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2493843330323 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6219254556196511691284329 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (294820074771 : Int) * (294820074771 : Int) * (6219254556196511691284329 : Int) = (86918876487978030702441 : Int) * 2493843330323 * 2493843330323 := by decide +kernel
  have hBridge6 : (q11EdgeS005G033082P03LogY * q11EdgeS005G033082P03LogY) = N3.frac (86918876487978030702441) (6219254556196511691284329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P03LogY ^ 2) = (q11EdgeS005G033082P03LogY * q11EdgeS005G033082P03LogY) := pow_two q11EdgeS005G033082P03LogY
  have hBridge8 : (q11EdgeS005G033082P03LogY ^ 2) = N3.frac (86918876487978030702441) (6219254556196511691284329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082P03LogH4 = N3.frac (69194070006553430880449588) (615706201063454657437148571) := by simp only [q11EdgeS005G033082P03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G033082P03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G033082P03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6219254556196511691284329 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (68411800118161628604127619 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (86918876487978030702441 : Int) * (1 : Int) * (68411800118161628604127619 : Int) = (86918876487978030702441 : Int) * 6219254556196511691284329 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G033082P03LogY ^ 2) * q11EdgeS005G033082P03LogH5) = N3.frac (86918876487978030702441) (68411800118161628604127619) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (68411800118161628604127619 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (615706201063454657437148571 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 68411800118161628604127619 + (86918876487978030702441 : Int) * 9) * (615706201063454657437148571 : Int) = (69194070006553430880449588 : Int) * 9 * 68411800118161628604127619 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G033082P03LogY ^ 2) * q11EdgeS005G033082P03LogH5)) = N3.frac (69194070006553430880449588) (615706201063454657437148571) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (615706201063454657437148571 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (615706201063454657437148571 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (69194070006553430880449588 : Int) * 615706201063454657437148571 = (69194070006553430880449588 : Int) * 615706201063454657437148571 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G033082P03LogY ^ 2) * q11EdgeS005G033082P03LogH5)) = q11EdgeS005G033082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G033082P03LogY ^ 2) 4 1 q11EdgeS005G033082P03LogH5 q11EdgeS005G033082P03LogH4 q11EdgeS005G033082P03LogH5_exact hBridge32
theorem q11EdgeS005G033082P03LogH3_exact : hsum (q11EdgeS005G033082P03LogY ^ 2) 3 3 = q11EdgeS005G033082P03LogH3 := by
  have hBridge1 : q11EdgeS005G033082P03LogY = N3.frac (294820074771) (2493843330323) := by simp only [q11EdgeS005G033082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2493843330323 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2493843330323 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6219254556196511691284329 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (294820074771 : Int) * (294820074771 : Int) * (6219254556196511691284329 : Int) = (86918876487978030702441 : Int) * 2493843330323 * 2493843330323 := by decide +kernel
  have hBridge6 : (q11EdgeS005G033082P03LogY * q11EdgeS005G033082P03LogY) = N3.frac (86918876487978030702441) (6219254556196511691284329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P03LogY ^ 2) = (q11EdgeS005G033082P03LogY * q11EdgeS005G033082P03LogY) := pow_two q11EdgeS005G033082P03LogY
  have hBridge8 : (q11EdgeS005G033082P03LogY ^ 2) = N3.frac (86918876487978030702441) (6219254556196511691284329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082P03LogH3 = N3.frac (430148165779392972257748243267196262361489920039335) (2978292797077372359099382105247030207822137115478557) := by simp only [q11EdgeS005G033082P03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G033082P03LogH4 = N3.frac (69194070006553430880449588) (615706201063454657437148571) := by simp only [q11EdgeS005G033082P03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6219254556196511691284329 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (615706201063454657437148571 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (425470399582481765585626015035290029688876730782651 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (86918876487978030702441 : Int) * (69194070006553430880449588 : Int) * (425470399582481765585626015035290029688876730782651 : Int) = (668252313844458096017461175986604667516169893812 : Int) * 6219254556196511691284329 * 615706201063454657437148571 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G033082P03LogY ^ 2) * q11EdgeS005G033082P03LogH4) = N3.frac (668252313844458096017461175986604667516169893812) (425470399582481765585626015035290029688876730782651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (425470399582481765585626015035290029688876730782651 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2978292797077372359099382105247030207822137115478557 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 425470399582481765585626015035290029688876730782651 + (668252313844458096017461175986604667516169893812 : Int) * 7) * (2978292797077372359099382105247030207822137115478557 : Int) = (430148165779392972257748243267196262361489920039335 : Int) * 7 * 425470399582481765585626015035290029688876730782651 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G033082P03LogY ^ 2) * q11EdgeS005G033082P03LogH4)) = N3.frac (430148165779392972257748243267196262361489920039335) (2978292797077372359099382105247030207822137115478557) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2978292797077372359099382105247030207822137115478557 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2978292797077372359099382105247030207822137115478557 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (430148165779392972257748243267196262361489920039335 : Int) * 2978292797077372359099382105247030207822137115478557 = (430148165779392972257748243267196262361489920039335 : Int) * 2978292797077372359099382105247030207822137115478557 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G033082P03LogY ^ 2) * q11EdgeS005G033082P03LogH4)) = q11EdgeS005G033082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G033082P03LogY ^ 2) 3 2 q11EdgeS005G033082P03LogH4 q11EdgeS005G033082P03LogH3 q11EdgeS005G033082P03LogH4_exact hBridge32
theorem q11EdgeS005G033082P03LogH2_exact : hsum (q11EdgeS005G033082P03LogY ^ 2) 2 4 = q11EdgeS005G033082P03LogH2 := by
  have hBridge1 : q11EdgeS005G033082P03LogY = N3.frac (294820074771) (2493843330323) := by simp only [q11EdgeS005G033082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2493843330323 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2493843330323 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6219254556196511691284329 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (294820074771 : Int) * (294820074771 : Int) * (6219254556196511691284329 : Int) = (86918876487978030702441 : Int) * 2493843330323 * 2493843330323 := by decide +kernel
  have hBridge6 : (q11EdgeS005G033082P03LogY * q11EdgeS005G033082P03LogY) = N3.frac (86918876487978030702441) (6219254556196511691284329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P03LogY ^ 2) = (q11EdgeS005G033082P03LogY * q11EdgeS005G033082P03LogY) := pow_two q11EdgeS005G033082P03LogY
  have hBridge8 : (q11EdgeS005G033082P03LogY ^ 2) = N3.frac (86918876487978030702441) (6219254556196511691284329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082P03LogH2 = N3.frac (18709701024375247663322099350226867573550324881639328600125003717878792216928) (92613805239553504417654547638329775727575275932833530931560529671083948166265) := by simp only [q11EdgeS005G033082P03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G033082P03LogH3 = N3.frac (430148165779392972257748243267196262361489920039335) (2978292797077372359099382105247030207822137115478557) := by simp only [q11EdgeS005G033082P03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6219254556196511691284329 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2978292797077372359099382105247030207822137115478557 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (18522761047910700883530909527665955145515055186566706186312105934216789633253 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (86918876487978030702441 : Int) * (430148165779392972257748243267196262361489920039335 : Int) * (18522761047910700883530909527665955145515055186566706186312105934216789633253 : Int) = (37387995292909355958237964512182485607053939014524482762579556732400516735 : Int) * 6219254556196511691284329 * 2978292797077372359099382105247030207822137115478557 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G033082P03LogY ^ 2) * q11EdgeS005G033082P03LogH3) = N3.frac (37387995292909355958237964512182485607053939014524482762579556732400516735) (18522761047910700883530909527665955145515055186566706186312105934216789633253) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (18522761047910700883530909527665955145515055186566706186312105934216789633253 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (92613805239553504417654547638329775727575275932833530931560529671083948166265 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 18522761047910700883530909527665955145515055186566706186312105934216789633253 + (37387995292909355958237964512182485607053939014524482762579556732400516735 : Int) * 5) * (92613805239553504417654547638329775727575275932833530931560529671083948166265 : Int) = (18709701024375247663322099350226867573550324881639328600125003717878792216928 : Int) * 5 * 18522761047910700883530909527665955145515055186566706186312105934216789633253 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G033082P03LogY ^ 2) * q11EdgeS005G033082P03LogH3)) = N3.frac (18709701024375247663322099350226867573550324881639328600125003717878792216928) (92613805239553504417654547638329775727575275932833530931560529671083948166265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (92613805239553504417654547638329775727575275932833530931560529671083948166265 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (92613805239553504417654547638329775727575275932833530931560529671083948166265 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (18709701024375247663322099350226867573550324881639328600125003717878792216928 : Int) * 92613805239553504417654547638329775727575275932833530931560529671083948166265 = (18709701024375247663322099350226867573550324881639328600125003717878792216928 : Int) * 92613805239553504417654547638329775727575275932833530931560529671083948166265 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G033082P03LogY ^ 2) * q11EdgeS005G033082P03LogH3)) = q11EdgeS005G033082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G033082P03LogY ^ 2) 2 3 q11EdgeS005G033082P03LogH3 q11EdgeS005G033082P03LogH2 q11EdgeS005G033082P03LogH3_exact hBridge32
theorem q11EdgeS005G033082P03LogH1_exact : hsum (q11EdgeS005G033082P03LogY ^ 2) 1 5 = q11EdgeS005G033082P03LogH1 := by
  have hBridge1 : q11EdgeS005G033082P03LogY = N3.frac (294820074771) (2493843330323) := by simp only [q11EdgeS005G033082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2493843330323 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2493843330323 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6219254556196511691284329 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (294820074771 : Int) * (294820074771 : Int) * (6219254556196511691284329 : Int) = (86918876487978030702441 : Int) * 2493843330323 * 2493843330323 := by decide +kernel
  have hBridge6 : (q11EdgeS005G033082P03LogY * q11EdgeS005G033082P03LogY) = N3.frac (86918876487978030702441) (6219254556196511691284329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P03LogY ^ 2) = (q11EdgeS005G033082P03LogY * q11EdgeS005G033082P03LogY) := pow_two q11EdgeS005G033082P03LogY
  have hBridge8 : (q11EdgeS005G033082P03LogY ^ 2) = N3.frac (86918876487978030702441) (6219254556196511691284329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082P03LogH1 = N3.frac (580867508780183503829237261304613504636256691945862133460329594413177759301051020474241776528754324929) (1727966490608368497777498846305543315075988870592701980525619655686691248186814503153896136606842883555) := by simp only [q11EdgeS005G033082P03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G033082P03LogH2 = N3.frac (18709701024375247663322099350226867573550324881639328600125003717878792216928) (92613805239553504417654547638329775727575275932833530931560529671083948166265) := by simp only [q11EdgeS005G033082P03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6219254556196511691284329 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (92613805239553504417654547638329775727575275932833530931560529671083948166265 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (575988830202789499259166282101847771691996290197567326841873218562230416062271501051298712202280961185 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (86918876487978030702441 : Int) * (18709701024375247663322099350226867573550324881639328600125003717878792216928 : Int) * (575988830202789499259166282101847771691996290197567326841873218562230416062271501051298712202280961185 : Int) = (1626226192464668190023659734255244314753467249431602206152125283649114412926506474314354775491121248 : Int) * 6219254556196511691284329 * 92613805239553504417654547638329775727575275932833530931560529671083948166265 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G033082P03LogY ^ 2) * q11EdgeS005G033082P03LogH2) = N3.frac (1626226192464668190023659734255244314753467249431602206152125283649114412926506474314354775491121248) (575988830202789499259166282101847771691996290197567326841873218562230416062271501051298712202280961185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (575988830202789499259166282101847771691996290197567326841873218562230416062271501051298712202280961185 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1727966490608368497777498846305543315075988870592701980525619655686691248186814503153896136606842883555 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 575988830202789499259166282101847771691996290197567326841873218562230416062271501051298712202280961185 + (1626226192464668190023659734255244314753467249431602206152125283649114412926506474314354775491121248 : Int) * 3) * (1727966490608368497777498846305543315075988870592701980525619655686691248186814503153896136606842883555 : Int) = (580867508780183503829237261304613504636256691945862133460329594413177759301051020474241776528754324929 : Int) * 3 * 575988830202789499259166282101847771691996290197567326841873218562230416062271501051298712202280961185 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G033082P03LogY ^ 2) * q11EdgeS005G033082P03LogH2)) = N3.frac (580867508780183503829237261304613504636256691945862133460329594413177759301051020474241776528754324929) (1727966490608368497777498846305543315075988870592701980525619655686691248186814503153896136606842883555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1727966490608368497777498846305543315075988870592701980525619655686691248186814503153896136606842883555 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1727966490608368497777498846305543315075988870592701980525619655686691248186814503153896136606842883555 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (580867508780183503829237261304613504636256691945862133460329594413177759301051020474241776528754324929 : Int) * 1727966490608368497777498846305543315075988870592701980525619655686691248186814503153896136606842883555 = (580867508780183503829237261304613504636256691945862133460329594413177759301051020474241776528754324929 : Int) * 1727966490608368497777498846305543315075988870592701980525619655686691248186814503153896136606842883555 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G033082P03LogY ^ 2) * q11EdgeS005G033082P03LogH2)) = q11EdgeS005G033082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G033082P03LogY ^ 2) 1 4 q11EdgeS005G033082P03LogH2 q11EdgeS005G033082P03LogH1 q11EdgeS005G033082P03LogH2_exact hBridge32
theorem q11EdgeS005G033082P03LogH0_exact : hsum (q11EdgeS005G033082P03LogY ^ 2) 0 6 = q11EdgeS005G033082P03LogH0 := by
  have hBridge1 : q11EdgeS005G033082P03LogY = N3.frac (294820074771) (2493843330323) := by simp only [q11EdgeS005G033082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2493843330323 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2493843330323 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6219254556196511691284329 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (294820074771 : Int) * (294820074771 : Int) * (6219254556196511691284329 : Int) = (86918876487978030702441 : Int) * 2493843330323 * 2493843330323 := by decide +kernel
  have hBridge6 : (q11EdgeS005G033082P03LogY * q11EdgeS005G033082P03LogY) = N3.frac (86918876487978030702441) (6219254556196511691284329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P03LogY ^ 2) = (q11EdgeS005G033082P03LogY * q11EdgeS005G033082P03LogY) := pow_two q11EdgeS005G033082P03LogY
  have hBridge8 : (q11EdgeS005G033082P03LogY ^ 2) = N3.frac (86918876487978030702441) (6219254556196511691284329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082P03LogH0 = N3.frac (3599050606974178957780616157463377237403018386037592138611788497604046051527655327431859963018844661188649719935821399456920428) (3582221156556997536360560890242688958994772386209831134807925398797165600877957070774859251522237242745277686141332057247769865) := by simp only [q11EdgeS005G033082P03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G033082P03LogH1 = N3.frac (580867508780183503829237261304613504636256691945862133460329594413177759301051020474241776528754324929) (1727966490608368497777498846305543315075988870592701980525619655686691248186814503153896136606842883555) := by simp only [q11EdgeS005G033082P03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6219254556196511691284329 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1727966490608368497777498846305543315075988870592701980525619655686691248186814503153896136606842883555 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3582221156556997536360560890242688958994772386209831134807925398797165600877957070774859251522237242745277686141332057247769865 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (86918876487978030702441 : Int) * (580867508780183503829237261304613504636256691945862133460329594413177759301051020474241776528754324929 : Int) * (3582221156556997536360560890242688958994772386209831134807925398797165600877957070774859251522237242745277686141332057247769865 : Int) = (16829450417181421420055267220688278408245999827761003803863098806880450649698256657000711496607418443372033794489342209150563 : Int) * 6219254556196511691284329 * 1727966490608368497777498846305543315075988870592701980525619655686691248186814503153896136606842883555 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G033082P03LogY ^ 2) * q11EdgeS005G033082P03LogH1) = N3.frac (16829450417181421420055267220688278408245999827761003803863098806880450649698256657000711496607418443372033794489342209150563) (3582221156556997536360560890242688958994772386209831134807925398797165600877957070774859251522237242745277686141332057247769865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3582221156556997536360560890242688958994772386209831134807925398797165600877957070774859251522237242745277686141332057247769865 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (3582221156556997536360560890242688958994772386209831134807925398797165600877957070774859251522237242745277686141332057247769865 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3582221156556997536360560890242688958994772386209831134807925398797165600877957070774859251522237242745277686141332057247769865 + (16829450417181421420055267220688278408245999827761003803863098806880450649698256657000711496607418443372033794489342209150563 : Int) * 1) * (3582221156556997536360560890242688958994772386209831134807925398797165600877957070774859251522237242745277686141332057247769865 : Int) = (3599050606974178957780616157463377237403018386037592138611788497604046051527655327431859963018844661188649719935821399456920428 : Int) * 1 * 3582221156556997536360560890242688958994772386209831134807925398797165600877957070774859251522237242745277686141332057247769865 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G033082P03LogY ^ 2) * q11EdgeS005G033082P03LogH1)) = N3.frac (3599050606974178957780616157463377237403018386037592138611788497604046051527655327431859963018844661188649719935821399456920428) (3582221156556997536360560890242688958994772386209831134807925398797165600877957070774859251522237242745277686141332057247769865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3582221156556997536360560890242688958994772386209831134807925398797165600877957070774859251522237242745277686141332057247769865 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3582221156556997536360560890242688958994772386209831134807925398797165600877957070774859251522237242745277686141332057247769865 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3599050606974178957780616157463377237403018386037592138611788497604046051527655327431859963018844661188649719935821399456920428 : Int) * 3582221156556997536360560890242688958994772386209831134807925398797165600877957070774859251522237242745277686141332057247769865 = (3599050606974178957780616157463377237403018386037592138611788497604046051527655327431859963018844661188649719935821399456920428 : Int) * 3582221156556997536360560890242688958994772386209831134807925398797165600877957070774859251522237242745277686141332057247769865 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G033082P03LogY ^ 2) * q11EdgeS005G033082P03LogH1)) = q11EdgeS005G033082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G033082P03LogY ^ 2) 0 5 q11EdgeS005G033082P03LogH1 q11EdgeS005G033082P03LogH0 q11EdgeS005G033082P03LogH1_exact hBridge32
theorem q11EdgeS005G033082P03LogP0_exact : (q11EdgeS005G033082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G033082P03LogP0 := by
  have hBridge1 : q11EdgeS005G033082P03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G033082P03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G033082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G033082P03LogP1_exact : (q11EdgeS005G033082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G033082P03LogP1 := by
  have hBridge1 : q11EdgeS005G033082P03LogP1 = N3.frac (86918876487978030702441) (6219254556196511691284329) := by simp only [q11EdgeS005G033082P03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G033082P03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G033082P03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G033082P03LogY = N3.frac (294820074771) (2493843330323) := by simp only [q11EdgeS005G033082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2493843330323 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2493843330323 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6219254556196511691284329 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (294820074771 : Int) * (294820074771 : Int) * (6219254556196511691284329 : Int) = (86918876487978030702441 : Int) * 2493843330323 * 2493843330323 := by decide +kernel
  have hBridge8 : (q11EdgeS005G033082P03LogY * q11EdgeS005G033082P03LogY) = N3.frac (86918876487978030702441) (6219254556196511691284329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082P03LogY ^ 2) = (q11EdgeS005G033082P03LogY * q11EdgeS005G033082P03LogY) := pow_two q11EdgeS005G033082P03LogY
  have hBridge10 : (q11EdgeS005G033082P03LogY ^ 2) = N3.frac (86918876487978030702441) (6219254556196511691284329) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6219254556196511691284329 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6219254556196511691284329 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (86918876487978030702441 : Int) * (6219254556196511691284329 : Int) = (86918876487978030702441 : Int) * 1 * 6219254556196511691284329 := by decide +kernel
  have hBridge15 : (q11EdgeS005G033082P03LogP0 * (q11EdgeS005G033082P03LogY ^ 2)) = N3.frac (86918876487978030702441) (6219254556196511691284329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6219254556196511691284329 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (6219254556196511691284329 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (86918876487978030702441 : Int) * 6219254556196511691284329 = (86918876487978030702441 : Int) * 6219254556196511691284329 := by decide +kernel
  have hBridge19 : (q11EdgeS005G033082P03LogP0 * (q11EdgeS005G033082P03LogY ^ 2)) = q11EdgeS005G033082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082P03LogY ^ 2) 0 q11EdgeS005G033082P03LogP0 q11EdgeS005G033082P03LogP1 q11EdgeS005G033082P03LogP0_exact hBridge19
theorem q11EdgeS005G033082P03LogP2_exact : (q11EdgeS005G033082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G033082P03LogP2 := by
  have hBridge1 : q11EdgeS005G033082P03LogP2 = N3.frac (7554891089932380120821882800864451235883358481) (38679127234771069598693274094117275426261520980241) := by simp only [q11EdgeS005G033082P03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G033082P03LogP1 = N3.frac (86918876487978030702441) (6219254556196511691284329) := by simp only [q11EdgeS005G033082P03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G033082P03LogY = N3.frac (294820074771) (2493843330323) := by simp only [q11EdgeS005G033082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2493843330323 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2493843330323 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6219254556196511691284329 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (294820074771 : Int) * (294820074771 : Int) * (6219254556196511691284329 : Int) = (86918876487978030702441 : Int) * 2493843330323 * 2493843330323 := by decide +kernel
  have hBridge8 : (q11EdgeS005G033082P03LogY * q11EdgeS005G033082P03LogY) = N3.frac (86918876487978030702441) (6219254556196511691284329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082P03LogY ^ 2) = (q11EdgeS005G033082P03LogY * q11EdgeS005G033082P03LogY) := pow_two q11EdgeS005G033082P03LogY
  have hBridge10 : (q11EdgeS005G033082P03LogY ^ 2) = N3.frac (86918876487978030702441) (6219254556196511691284329) := hBridge9.trans hBridge8
  have hInt11 : (6219254556196511691284329 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6219254556196511691284329 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (38679127234771069598693274094117275426261520980241 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (86918876487978030702441 : Int) * (86918876487978030702441 : Int) * (38679127234771069598693274094117275426261520980241 : Int) = (7554891089932380120821882800864451235883358481 : Int) * 6219254556196511691284329 * 6219254556196511691284329 := by decide +kernel
  have hBridge15 : (q11EdgeS005G033082P03LogP1 * (q11EdgeS005G033082P03LogY ^ 2)) = N3.frac (7554891089932380120821882800864451235883358481) (38679127234771069598693274094117275426261520980241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (38679127234771069598693274094117275426261520980241 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (38679127234771069598693274094117275426261520980241 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (7554891089932380120821882800864451235883358481 : Int) * 38679127234771069598693274094117275426261520980241 = (7554891089932380120821882800864451235883358481 : Int) * 38679127234771069598693274094117275426261520980241 := by decide +kernel
  have hBridge19 : (q11EdgeS005G033082P03LogP1 * (q11EdgeS005G033082P03LogY ^ 2)) = q11EdgeS005G033082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082P03LogY ^ 2) 1 q11EdgeS005G033082P03LogP1 q11EdgeS005G033082P03LogP2 q11EdgeS005G033082P03LogP1_exact hBridge19
theorem q11EdgeS005G033082P03LogP3_exact : (q11EdgeS005G033082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G033082P03LogP3 := by
  have hBridge1 : q11EdgeS005G033082P03LogP3 = N3.frac (656662645525958272343203185927885304286753773913039927927314644752121) (240555338284554556928972851008648768123572145280087093328728648496321943289) := by simp only [q11EdgeS005G033082P03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G033082P03LogP2 = N3.frac (7554891089932380120821882800864451235883358481) (38679127234771069598693274094117275426261520980241) := by simp only [q11EdgeS005G033082P03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G033082P03LogY = N3.frac (294820074771) (2493843330323) := by simp only [q11EdgeS005G033082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2493843330323 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2493843330323 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6219254556196511691284329 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (294820074771 : Int) * (294820074771 : Int) * (6219254556196511691284329 : Int) = (86918876487978030702441 : Int) * 2493843330323 * 2493843330323 := by decide +kernel
  have hBridge8 : (q11EdgeS005G033082P03LogY * q11EdgeS005G033082P03LogY) = N3.frac (86918876487978030702441) (6219254556196511691284329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082P03LogY ^ 2) = (q11EdgeS005G033082P03LogY * q11EdgeS005G033082P03LogY) := pow_two q11EdgeS005G033082P03LogY
  have hBridge10 : (q11EdgeS005G033082P03LogY ^ 2) = N3.frac (86918876487978030702441) (6219254556196511691284329) := hBridge9.trans hBridge8
  have hInt11 : (38679127234771069598693274094117275426261520980241 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6219254556196511691284329 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (240555338284554556928972851008648768123572145280087093328728648496321943289 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7554891089932380120821882800864451235883358481 : Int) * (86918876487978030702441 : Int) * (240555338284554556928972851008648768123572145280087093328728648496321943289 : Int) = (656662645525958272343203185927885304286753773913039927927314644752121 : Int) * 38679127234771069598693274094117275426261520980241 * 6219254556196511691284329 := by decide +kernel
  have hBridge15 : (q11EdgeS005G033082P03LogP2 * (q11EdgeS005G033082P03LogY ^ 2)) = N3.frac (656662645525958272343203185927885304286753773913039927927314644752121) (240555338284554556928972851008648768123572145280087093328728648496321943289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (240555338284554556928972851008648768123572145280087093328728648496321943289 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (240555338284554556928972851008648768123572145280087093328728648496321943289 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (656662645525958272343203185927885304286753773913039927927314644752121 : Int) * 240555338284554556928972851008648768123572145280087093328728648496321943289 = (656662645525958272343203185927885304286753773913039927927314644752121 : Int) * 240555338284554556928972851008648768123572145280087093328728648496321943289 := by decide +kernel
  have hBridge19 : (q11EdgeS005G033082P03LogP2 * (q11EdgeS005G033082P03LogY ^ 2)) = q11EdgeS005G033082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082P03LogY ^ 2) 2 q11EdgeS005G033082P03LogP2 q11EdgeS005G033082P03LogP3 q11EdgeS005G033082P03LogP2_exact hBridge19
theorem q11EdgeS005G033082P03LogP4_exact : (q11EdgeS005G033082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G033082P03LogP4 := by
  have hBridge1 : q11EdgeS005G033082P03LogP4 = N3.frac (57076379380739666454585304146610237047367801695449894996205421662756319485476670275954627361) (1496074883643609088984847485978825381018172182331343706082787580681117963798107794938438213512418081) := by simp only [q11EdgeS005G033082P03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G033082P03LogP3 = N3.frac (656662645525958272343203185927885304286753773913039927927314644752121) (240555338284554556928972851008648768123572145280087093328728648496321943289) := by simp only [q11EdgeS005G033082P03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G033082P03LogY = N3.frac (294820074771) (2493843330323) := by simp only [q11EdgeS005G033082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2493843330323 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2493843330323 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6219254556196511691284329 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (294820074771 : Int) * (294820074771 : Int) * (6219254556196511691284329 : Int) = (86918876487978030702441 : Int) * 2493843330323 * 2493843330323 := by decide +kernel
  have hBridge8 : (q11EdgeS005G033082P03LogY * q11EdgeS005G033082P03LogY) = N3.frac (86918876487978030702441) (6219254556196511691284329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082P03LogY ^ 2) = (q11EdgeS005G033082P03LogY * q11EdgeS005G033082P03LogY) := pow_two q11EdgeS005G033082P03LogY
  have hBridge10 : (q11EdgeS005G033082P03LogY ^ 2) = N3.frac (86918876487978030702441) (6219254556196511691284329) := hBridge9.trans hBridge8
  have hInt11 : (240555338284554556928972851008648768123572145280087093328728648496321943289 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6219254556196511691284329 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1496074883643609088984847485978825381018172182331343706082787580681117963798107794938438213512418081 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (656662645525958272343203185927885304286753773913039927927314644752121 : Int) * (86918876487978030702441 : Int) * (1496074883643609088984847485978825381018172182331343706082787580681117963798107794938438213512418081 : Int) = (57076379380739666454585304146610237047367801695449894996205421662756319485476670275954627361 : Int) * 240555338284554556928972851008648768123572145280087093328728648496321943289 * 6219254556196511691284329 := by decide +kernel
  have hBridge15 : (q11EdgeS005G033082P03LogP3 * (q11EdgeS005G033082P03LogY ^ 2)) = N3.frac (57076379380739666454585304146610237047367801695449894996205421662756319485476670275954627361) (1496074883643609088984847485978825381018172182331343706082787580681117963798107794938438213512418081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1496074883643609088984847485978825381018172182331343706082787580681117963798107794938438213512418081 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1496074883643609088984847485978825381018172182331343706082787580681117963798107794938438213512418081 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (57076379380739666454585304146610237047367801695449894996205421662756319485476670275954627361 : Int) * 1496074883643609088984847485978825381018172182331343706082787580681117963798107794938438213512418081 = (57076379380739666454585304146610237047367801695449894996205421662756319485476670275954627361 : Int) * 1496074883643609088984847485978825381018172182331343706082787580681117963798107794938438213512418081 := by decide +kernel
  have hBridge19 : (q11EdgeS005G033082P03LogP3 * (q11EdgeS005G033082P03LogY ^ 2)) = q11EdgeS005G033082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082P03LogY ^ 2) 3 q11EdgeS005G033082P03LogP3 q11EdgeS005G033082P03LogP4 q11EdgeS005G033082P03LogP3_exact hBridge19
theorem q11EdgeS005G033082P03LogP5_exact : (q11EdgeS005G033082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G033082P03LogP5 := by
  have hBridge1 : q11EdgeS005G033082P03LogP5 = N3.frac (4961014769775487066686211070493274242689818364215997265954585230741529180915216255390317025134579410316723228088201) (9304470536511681912624833481149841451934473730415145804695910126745884677605083300713920133823992838299422561406057291552649) := by simp only [q11EdgeS005G033082P03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G033082P03LogP4 = N3.frac (57076379380739666454585304146610237047367801695449894996205421662756319485476670275954627361) (1496074883643609088984847485978825381018172182331343706082787580681117963798107794938438213512418081) := by simp only [q11EdgeS005G033082P03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G033082P03LogY = N3.frac (294820074771) (2493843330323) := by simp only [q11EdgeS005G033082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2493843330323 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2493843330323 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6219254556196511691284329 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (294820074771 : Int) * (294820074771 : Int) * (6219254556196511691284329 : Int) = (86918876487978030702441 : Int) * 2493843330323 * 2493843330323 := by decide +kernel
  have hBridge8 : (q11EdgeS005G033082P03LogY * q11EdgeS005G033082P03LogY) = N3.frac (86918876487978030702441) (6219254556196511691284329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082P03LogY ^ 2) = (q11EdgeS005G033082P03LogY * q11EdgeS005G033082P03LogY) := pow_two q11EdgeS005G033082P03LogY
  have hBridge10 : (q11EdgeS005G033082P03LogY ^ 2) = N3.frac (86918876487978030702441) (6219254556196511691284329) := hBridge9.trans hBridge8
  have hInt11 : (1496074883643609088984847485978825381018172182331343706082787580681117963798107794938438213512418081 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6219254556196511691284329 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (9304470536511681912624833481149841451934473730415145804695910126745884677605083300713920133823992838299422561406057291552649 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (57076379380739666454585304146610237047367801695449894996205421662756319485476670275954627361 : Int) * (86918876487978030702441 : Int) * (9304470536511681912624833481149841451934473730415145804695910126745884677605083300713920133823992838299422561406057291552649 : Int) = (4961014769775487066686211070493274242689818364215997265954585230741529180915216255390317025134579410316723228088201 : Int) * 1496074883643609088984847485978825381018172182331343706082787580681117963798107794938438213512418081 * 6219254556196511691284329 := by decide +kernel
  have hBridge15 : (q11EdgeS005G033082P03LogP4 * (q11EdgeS005G033082P03LogY ^ 2)) = N3.frac (4961014769775487066686211070493274242689818364215997265954585230741529180915216255390317025134579410316723228088201) (9304470536511681912624833481149841451934473730415145804695910126745884677605083300713920133823992838299422561406057291552649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9304470536511681912624833481149841451934473730415145804695910126745884677605083300713920133823992838299422561406057291552649 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (9304470536511681912624833481149841451934473730415145804695910126745884677605083300713920133823992838299422561406057291552649 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4961014769775487066686211070493274242689818364215997265954585230741529180915216255390317025134579410316723228088201 : Int) * 9304470536511681912624833481149841451934473730415145804695910126745884677605083300713920133823992838299422561406057291552649 = (4961014769775487066686211070493274242689818364215997265954585230741529180915216255390317025134579410316723228088201 : Int) * 9304470536511681912624833481149841451934473730415145804695910126745884677605083300713920133823992838299422561406057291552649 := by decide +kernel
  have hBridge19 : (q11EdgeS005G033082P03LogP4 * (q11EdgeS005G033082P03LogY ^ 2)) = q11EdgeS005G033082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082P03LogY ^ 2) 4 q11EdgeS005G033082P03LogP4 q11EdgeS005G033082P03LogP5 q11EdgeS005G033082P03LogP4_exact hBridge19
theorem q11EdgeS005G033082P03LogP6_exact : (q11EdgeS005G033082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G033082P03LogP6 := by
  have hBridge1 : q11EdgeS005G033082P03LogP6 = N3.frac (431205830029150325829668407933910979687978112627698622313069157206408268785102901173286621808970595730734613965993432242086371285533998641) (57866870777196479323949908203462341851130009008310103241405360665718437766740247042439261239022926844250442383949962728072124780586757934169332137521) := by simp only [q11EdgeS005G033082P03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G033082P03LogP5 = N3.frac (4961014769775487066686211070493274242689818364215997265954585230741529180915216255390317025134579410316723228088201) (9304470536511681912624833481149841451934473730415145804695910126745884677605083300713920133823992838299422561406057291552649) := by simp only [q11EdgeS005G033082P03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G033082P03LogY = N3.frac (294820074771) (2493843330323) := by simp only [q11EdgeS005G033082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2493843330323 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2493843330323 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6219254556196511691284329 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (294820074771 : Int) * (294820074771 : Int) * (6219254556196511691284329 : Int) = (86918876487978030702441 : Int) * 2493843330323 * 2493843330323 := by decide +kernel
  have hBridge8 : (q11EdgeS005G033082P03LogY * q11EdgeS005G033082P03LogY) = N3.frac (86918876487978030702441) (6219254556196511691284329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082P03LogY ^ 2) = (q11EdgeS005G033082P03LogY * q11EdgeS005G033082P03LogY) := pow_two q11EdgeS005G033082P03LogY
  have hBridge10 : (q11EdgeS005G033082P03LogY ^ 2) = N3.frac (86918876487978030702441) (6219254556196511691284329) := hBridge9.trans hBridge8
  have hInt11 : (9304470536511681912624833481149841451934473730415145804695910126745884677605083300713920133823992838299422561406057291552649 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6219254556196511691284329 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (57866870777196479323949908203462341851130009008310103241405360665718437766740247042439261239022926844250442383949962728072124780586757934169332137521 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4961014769775487066686211070493274242689818364215997265954585230741529180915216255390317025134579410316723228088201 : Int) * (86918876487978030702441 : Int) * (57866870777196479323949908203462341851130009008310103241405360665718437766740247042439261239022926844250442383949962728072124780586757934169332137521 : Int) = (431205830029150325829668407933910979687978112627698622313069157206408268785102901173286621808970595730734613965993432242086371285533998641 : Int) * 9304470536511681912624833481149841451934473730415145804695910126745884677605083300713920133823992838299422561406057291552649 * 6219254556196511691284329 := by decide +kernel
  have hBridge15 : (q11EdgeS005G033082P03LogP5 * (q11EdgeS005G033082P03LogY ^ 2)) = N3.frac (431205830029150325829668407933910979687978112627698622313069157206408268785102901173286621808970595730734613965993432242086371285533998641) (57866870777196479323949908203462341851130009008310103241405360665718437766740247042439261239022926844250442383949962728072124780586757934169332137521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (57866870777196479323949908203462341851130009008310103241405360665718437766740247042439261239022926844250442383949962728072124780586757934169332137521 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (57866870777196479323949908203462341851130009008310103241405360665718437766740247042439261239022926844250442383949962728072124780586757934169332137521 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (431205830029150325829668407933910979687978112627698622313069157206408268785102901173286621808970595730734613965993432242086371285533998641 : Int) * 57866870777196479323949908203462341851130009008310103241405360665718437766740247042439261239022926844250442383949962728072124780586757934169332137521 = (431205830029150325829668407933910979687978112627698622313069157206408268785102901173286621808970595730734613965993432242086371285533998641 : Int) * 57866870777196479323949908203462341851130009008310103241405360665718437766740247042439261239022926844250442383949962728072124780586757934169332137521 := by decide +kernel
  have hBridge19 : (q11EdgeS005G033082P03LogP5 * (q11EdgeS005G033082P03LogY ^ 2)) = q11EdgeS005G033082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082P03LogY ^ 2) 5 q11EdgeS005G033082P03LogP5 q11EdgeS005G033082P03LogP6 q11EdgeS005G033082P03LogP5_exact hBridge19
def q11EdgeS005G033082P03LogPositive : QI := ⟨((-250467678335 : Rat) / 549755813888), ((-62616919583 : Rat) / 137438953472)⟩
theorem q11EdgeS005G033082P03LogPositive_exact : logPos q11EdgeS005G033082P03LogArgument q11EdgeS005G033082P03LogK = q11EdgeS005G033082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G033082P03LogArgument q11EdgeS005G033082P03LogK q11EdgeS005G033082P03LogDown q11EdgeS005G033082P03LogUp q11EdgeS005G033082P03LogY q11EdgeS005G033082P03LogH0 q11EdgeS005G033082P03LogP6 q11EdgeS005G033082P03LogPositive
    q11EdgeS005G033082P03LogDown_exact q11EdgeS005G033082P03LogUp_exact q11EdgeS005G033082P03LogY_exact q11EdgeS005G033082P03LogH0_exact q11EdgeS005G033082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G033082P03LogDown = N3.frac (1394331702547) (1099511627776) := by simp only [q11EdgeS005G033082P03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G033082P03LogUp = N3.frac (348582925637) (274877906944) := by simp only [q11EdgeS005G033082P03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G033082P03LogY = N3.frac (294820074771) (2493843330323) := by simp only [q11EdgeS005G033082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G033082P03LogH0 = N3.frac (3599050606974178957780616157463377237403018386037592138611788497604046051527655327431859963018844661188649719935821399456920428) (3582221156556997536360560890242688958994772386209831134807925398797165600877957070774859251522237242745277686141332057247769865) := by simp only [q11EdgeS005G033082P03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G033082P03LogP6 = N3.frac (431205830029150325829668407933910979687978112627698622313069157206408268785102901173286621808970595730734613965993432242086371285533998641) (57866870777196479323949908203462341851130009008310103241405360665718437766740247042439261239022926844250442383949962728072124780586757934169332137521) := by simp only [q11EdgeS005G033082P03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1394331702547 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G033082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2493843330323 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2493843330323 ≤ (294820074771 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G033082P03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2493843330323 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3582221156556997536360560890242688958994772386209831134807925398797165600877957070774859251522237242745277686141332057247769865 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8933498339021611504447127455435053109202145153972882836712851043470861360466419874061800809957803232739584275988119080906179289696280116395 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (294820074771 : Int) * (3599050606974178957780616157463377237403018386037592138611788497604046051527655327431859963018844661188649719935821399456920428 : Int) * (8933498339021611504447127455435053109202145153972882836712851043470861360466419874061800809957803232739584275988119080906179289696280116395 : Int) = (1061072369052740374399216107757803586825337298432690656722329281005662611263510662407777441704817077893671872168007074309191139376357321988 : Int) * 2493843330323 * 3582221156556997536360560890242688958994772386209831134807925398797165600877957070774859251522237242745277686141332057247769865 := by decide +kernel
  have hBridge21 : (q11EdgeS005G033082P03LogY * q11EdgeS005G033082P03LogH0) = N3.frac (1061072369052740374399216107757803586825337298432690656722329281005662611263510662407777441704817077893671872168007074309191139376357321988) (8933498339021611504447127455435053109202145153972882836712851043470861360466419874061800809957803232739584275988119080906179289696280116395) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (8933498339021611504447127455435053109202145153972882836712851043470861360466419874061800809957803232739584275988119080906179289696280116395 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (8933498339021611504447127455435053109202145153972882836712851043470861360466419874061800809957803232739584275988119080906179289696280116395 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (1061072369052740374399216107757803586825337298432690656722329281005662611263510662407777441704817077893671872168007074309191139376357321988 : Int) * (8933498339021611504447127455435053109202145153972882836712851043470861360466419874061800809957803232739584275988119080906179289696280116395 : Int) = (2122144738105480748798432215515607173650674596865381313444658562011325222527021324815554883409634155787343744336014148618382278752714643976 : Int) * 1 * 8933498339021611504447127455435053109202145153972882836712851043470861360466419874061800809957803232739584275988119080906179289696280116395 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G033082P03LogY * q11EdgeS005G033082P03LogH0)) = N3.frac (2122144738105480748798432215515607173650674596865381313444658562011325222527021324815554883409634155787343744336014148618382278752714643976) (8933498339021611504447127455435053109202145153972882836712851043470861360466419874061800809957803232739584275988119080906179289696280116395) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2493843330323 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (57866870777196479323949908203462341851130009008310103241405360665718437766740247042439261239022926844250442383949962728072124780586757934169332137521 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (144310909734374355322549850648952664481338762346129058449874301869420217177632316327996478365772743207816319959455806493167110104161296064582290854448082865349283 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (294820074771 : Int) * (431205830029150325829668407933910979687978112627698622313069157206408268785102901173286621808970595730734613965993432242086371285533998641 : Int) * (144310909734374355322549850648952664481338762346129058449874301869420217177632316327996478365772743207816319959455806493167110104161296064582290854448082865349283 : Int) = (127128135050885216170701852637212164658067569414709567115992737898087239283576702654837385469534710311875592272212004544906826155441200870002232386211 : Int) * 2493843330323 * 57866870777196479323949908203462341851130009008310103241405360665718437766740247042439261239022926844250442383949962728072124780586757934169332137521 := by decide +kernel
  have hBridge31 : (q11EdgeS005G033082P03LogY * q11EdgeS005G033082P03LogP6) = N3.frac (127128135050885216170701852637212164658067569414709567115992737898087239283576702654837385469534710311875592272212004544906826155441200870002232386211) (144310909734374355322549850648952664481338762346129058449874301869420217177632316327996478365772743207816319959455806493167110104161296064582290854448082865349283) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2493843330323 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2493843330323 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (6219254556196511691284329 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (294820074771 : Int) * (294820074771 : Int) * (6219254556196511691284329 : Int) = (86918876487978030702441 : Int) * 2493843330323 * 2493843330323 := by decide +kernel
  have hBridge36 : (q11EdgeS005G033082P03LogY * q11EdgeS005G033082P03LogY) = N3.frac (86918876487978030702441) (6219254556196511691284329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G033082P03LogY ^ 2) = (q11EdgeS005G033082P03LogY * q11EdgeS005G033082P03LogY) := pow_two q11EdgeS005G033082P03LogY
  have hBridge38 : (q11EdgeS005G033082P03LogY ^ 2) = N3.frac (86918876487978030702441) (6219254556196511691284329) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (6219254556196511691284329 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (6219254556196511691284329 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 6219254556196511691284329 - (86918876487978030702441 : Int) * 1) * (6219254556196511691284329 : Int) = (6132335679708533660581888 : Int) * 1 * 6219254556196511691284329 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G033082P03LogY ^ 2)) = N3.frac (6132335679708533660581888) (6219254556196511691284329) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (144310909734374355322549850648952664481338762346129058449874301869420217177632316327996478365772743207816319959455806493167110104161296064582290854448082865349283 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (6219254556196511691284329 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (142294053529867923274668014451598689912742371749585521525880611917119622557415851029015304191377054987893333742926912471112556503563224924265900911642504935243776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (6132335679708533660581888 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (127128135050885216170701852637212164658067569414709567115992737898087239283576702654837385469534710311875592272212004544906826155441200870002232386211 : Int) * 6219254556196511691284329 * (142294053529867923274668014451598689912742371749585521525880611917119622557415851029015304191377054987893333742926912471112556503563224924265900911642504935243776 : Int) = (127128135050885216170701852637212164658067569414709567115992737898087239283576702654837385469534710311875592272212004544906826155441200870002232386211 : Int) * 144310909734374355322549850648952664481338762346129058449874301869420217177632316327996478365772743207816319959455806493167110104161296064582290854448082865349283 * (6132335679708533660581888 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G033082P03LogY * q11EdgeS005G033082P03LogP6) / ((1 : Rat) - (q11EdgeS005G033082P03LogY ^ 2))) = N3.frac (127128135050885216170701852637212164658067569414709567115992737898087239283576702654837385469534710311875592272212004544906826155441200870002232386211) (142294053529867923274668014451598689912742371749585521525880611917119622557415851029015304191377054987893333742926912471112556503563224924265900911642504935243776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (142294053529867923274668014451598689912742371749585521525880611917119622557415851029015304191377054987893333742926912471112556503563224924265900911642504935243776 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (71147026764933961637334007225799344956371185874792760762940305958559811278707925514507652095688527493946666871463456235556278251781612462132950455821252467621888 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (127128135050885216170701852637212164658067569414709567115992737898087239283576702654837385469534710311875592272212004544906826155441200870002232386211 : Int) * (71147026764933961637334007225799344956371185874792760762940305958559811278707925514507652095688527493946666871463456235556278251781612462132950455821252467621888 : Int) = (127128135050885216170701852637212164658067569414709567115992737898087239283576702654837385469534710311875592272212004544906826155441200870002232386211 : Int) * 1 * 142294053529867923274668014451598689912742371749585521525880611917119622557415851029015304191377054987893333742926912471112556503563224924265900911642504935243776 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G033082P03LogY * q11EdgeS005G033082P03LogP6) / ((1 : Rat) - (q11EdgeS005G033082P03LogY ^ 2)))) = N3.frac (127128135050885216170701852637212164658067569414709567115992737898087239283576702654837385469534710311875592272212004544906826155441200870002232386211) (71147026764933961637334007225799344956371185874792760762940305958559811278707925514507652095688527493946666871463456235556278251781612462132950455821252467621888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (-1 : Rat) = N3.frac (-1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-1 : Int)
  have hBridge60 : (q11EdgeS005G033082P03LogK : Rat) = (-1 : Rat) := by simp only [q11EdgeS005G033082P03LogK, Int.cast_ofNat, Int.cast_neg, Int.cast_one]
  have hBridge61 : (q11EdgeS005G033082P03LogK : Rat) = N3.frac (-1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (-1 : Int) * 1 < (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (q11EdgeS005G033082P03LogK : Rat) < (0 : Rat) := by simpa only [hBridge61, hBridge1] using N3.lt hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((348582925637 : Int) * 1099511627776 - (1394331702547 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G033082P03LogUp - q11EdgeS005G033082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1394331702547 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1394331702547 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1394331702547 : Int) = (1 : Int) * 1099511627776 * (1394331702547 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G033082P03LogUp - q11EdgeS005G033082P03LogDown) / q11EdgeS005G033082P03LogDown) = N3.frac (1) (1394331702547) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (8933498339021611504447127455435053109202145153972882836712851043470861360466419874061800809957803232739584275988119080906179289696280116395 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (71147026764933961637334007225799344956371185874792760762940305958559811278707925514507652095688527493946666871463456235556278251781612462132950455821252467621888 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (559012353153052555721910056774137710371487889016228834565959546817255660046990843328274409323267001738152382561498584707942186263998383631044610724309840817029120 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((2122144738105480748798432215515607173650674596865381313444658562011325222527021324815554883409634155787343744336014148618382278752714643976 : Int) * 71147026764933961637334007225799344956371185874792760762940305958559811278707925514507652095688527493946666871463456235556278251781612462132950455821252467621888 - (127128135050885216170701852637212164658067569414709567115992737898087239283576702654837385469534710311875592272212004544906826155441200870002232386211 : Int) * 8933498339021611504447127455435053109202145153972882836712851043470861360466419874061800809957803232739584275988119080906179289696280116395) * (559012353153052555721910056774137710371487889016228834565959546817255660046990843328274409323267001738152382561498584707942186263998383631044610724309840817029120 : Int) = (132792896886653803845811723840717863139527869478374704291576863410682891796973948369499511468640583981506179803546240476193849091771207279338488409029287060984941 : Int) * 8933498339021611504447127455435053109202145153972882836712851043470861360466419874061800809957803232739584275988119080906179289696280116395 * 71147026764933961637334007225799344956371185874792760762940305958559811278707925514507652095688527493946666871463456235556278251781612462132950455821252467621888 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G033082P03LogY * q11EdgeS005G033082P03LogH0)) - ((2 : Rat) * ((q11EdgeS005G033082P03LogY * q11EdgeS005G033082P03LogP6) / ((1 : Rat) - (q11EdgeS005G033082P03LogY ^ 2))))) = N3.frac (132792896886653803845811723840717863139527869478374704291576863410682891796973948369499511468640583981506179803546240476193849091771207279338488409029287060984941) (559012353153052555721910056774137710371487889016228834565959546817255660046990843328274409323267001738152382561498584707942186263998383631044610724309840817029120) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (-1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G033082P03LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (559012353153052555721910056774137710371487889016228834565959546817255660046990843328274409323267001738152382561498584707942186263998383631044610724309840817029120 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (53311572375588660785857206036962290799282826329825290161701159173703733448695263226344529087378215955558050399923189612192362429046476710419140884810432512000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((132792896886653803845811723840717863139527869478374704291576863410682891796973948369499511468640583981506179803546240476193849091771207279338488409029287060984941 : Int) * 500000000000000000000 + (-346573590279972654709 : Int) * 559012353153052555721910056774137710371487889016228834565959546817255660046990843328274409323267001738152382561498584707942186263998383631044610724309840817029120) * (53311572375588660785857206036962290799282826329825290161701159173703733448695263226344529087378215955558050399923189612192362429046476710419140884810432512000000000000000000000 : Int) = (-24288648567158224925937022919734592517708416020534719501756326566153106353406496032327634602280714200675694260991722083772624335118463374016590912328813309685966912906198169891 : Int) * 559012353153052555721910056774137710371487889016228834565959546817255660046990843328274409323267001738152382561498584707942186263998383631044610724309840817029120 * 500000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G033082P03LogY * q11EdgeS005G033082P03LogH0)) - ((2 : Rat) * ((q11EdgeS005G033082P03LogY * q11EdgeS005G033082P03LogP6) / ((1 : Rat) - (q11EdgeS005G033082P03LogY ^ 2))))) + ((q11EdgeS005G033082P03LogK : Rat) * L2.hi)) = N3.frac (-24288648567158224925937022919734592517708416020534719501756326566153106353406496032327634602280714200675694260991722083772624335118463374016590912328813309685966912906198169891) (53311572375588660785857206036962290799282826329825290161701159173703733448695263226344529087378215955558050399923189612192362429046476710419140884810432512000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (8933498339021611504447127455435053109202145153972882836712851043470861360466419874061800809957803232739584275988119080906179289696280116395 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (71147026764933961637334007225799344956371185874792760762940305958559811278707925514507652095688527493946666871463456235556278251781612462132950455821252467621888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (3913086472071367890053370397418963972600415223113601841961716827720789620328935903297920865262869012167066677930490092955595303847988685417312275070168885719203840 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((2122144738105480748798432215515607173650674596865381313444658562011325222527021324815554883409634155787343744336014148618382278752714643976 : Int) * 71147026764933961637334007225799344956371185874792760762940305958559811278707925514507652095688527493946666871463456235556278251781612462132950455821252467621888 + (127128135050885216170701852637212164658067569414709567115992737898087239283576702654837385469534710311875592272212004544906826155441200870002232386211 : Int) * 8933498339021611504447127455435053109202145153972882836712851043470861360466419874061800809957803232739584275988119080906179289696280116395) * (3913086472071367890053370397418963972600415223113601841961716827720789620328935903297920865262869012167066677930490092955595303847988685417312275070168885719203840 : Int) = (929550278220560721776279440663802245766788424461010362676656096257539443747607234907690017572516200272192076759129998483300264142338201832467950958905254989377797 : Int) * 8933498339021611504447127455435053109202145153972882836712851043470861360466419874061800809957803232739584275988119080906179289696280116395 * 71147026764933961637334007225799344956371185874792760762940305958559811278707925514507652095688527493946666871463456235556278251781612462132950455821252467621888 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G033082P03LogY * q11EdgeS005G033082P03LogH0)) + ((2 : Rat) * ((q11EdgeS005G033082P03LogY * q11EdgeS005G033082P03LogP6) / ((1 : Rat) - (q11EdgeS005G033082P03LogY ^ 2))))) = N3.frac (929550278220560721776279440663802245766788424461010362676656096257539443747607234907690017572516200272192076759129998483300264142338201832467950958905254989377797) (3913086472071367890053370397418963972600415223113601841961716827720789620328935903297920865262869012167066677930490092955595303847988685417312275070168885719203840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (3913086472071367890053370397418963972600415223113601841961716827720789620328935903297920865262869012167066677930490092955595303847988685417312275070168885719203840 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1394331702547 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (3913086472071367890053370397418963972600415223113601841961716827720789620328935903297920865262869012167066677930490092955595303847988685417312275070168885719203840 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((929550278220560721776279440663802245766788424461010362676656096257539443747607234907690017572516200272192076759129998483300264142338201832467950958905254989377797 : Int) * 1394331702547 + (1 : Int) * 3913086472071367890053370397418963972600415223113601841961716827720789620328935903297920865262869012167066677930490092955595303847988685417312275070168885719203840) * (3913086472071367890053370397418963972600415223113601841961716827720789620328935903297920865262869012167066677930490092955595303847988685417312275070168885719203840 : Int) = (929550278223367146147842824767944345587203491930252608534620597560727294965865654025196090489749562423443099462645031421357758782762109898739624220456549045088517 : Int) * 3913086472071367890053370397418963972600415223113601841961716827720789620328935903297920865262869012167066677930490092955595303847988685417312275070168885719203840 * 1394331702547 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G033082P03LogY * q11EdgeS005G033082P03LogH0)) + ((2 : Rat) * ((q11EdgeS005G033082P03LogY * q11EdgeS005G033082P03LogP6) / ((1 : Rat) - (q11EdgeS005G033082P03LogY ^ 2))))) + ((q11EdgeS005G033082P03LogUp - q11EdgeS005G033082P03LogDown) / q11EdgeS005G033082P03LogDown)) = N3.frac (929550278223367146147842824767944345587203491930252608534620597560727294965865654025196090489749562423443099462645031421357758782762109898739624220456549045088517) (3913086472071367890053370397418963972600415223113601841961716827720789620328935903297920865262869012167066677930490092955595303847988685417312275070168885719203840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (-1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G033082P03LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (3913086472071367890053370397418963972600415223113601841961716827720789620328935903297920865262869012167066677930490092955595303847988685417312275070168885719203840 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (373181006629120625501000442258736035594979784308777031131908114215926134140866842584411703611647511688906352799462327285346537003325336972933986193673027584000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((929550278223367146147842824767944345587203491930252608534620597560727294965865654025196090489749562423443099462645031421357758782762109898739624220456549045088517 : Int) * 1000000000000000000000 + (-693147180559945309417 : Int) * 3913086472071367890053370397418963972600415223113601841961716827720789620328935903297920865262869012167066677930490092955595303847988685417312275070168885719203840) * (373181006629120625501000442258736035594979784308777031131908114215926134140866842584411703611647511688906352799462327285346537003325336972933986193673027584000000000000000000000 : Int) = (-170020539968506305786579126148306153714069521581776269919678875262363292799478546770587770921791338129228822066867036933880763208311872532345929871838313469657690872350397755403 : Int) * 3913086472071367890053370397418963972600415223113601841961716827720789620328935903297920865262869012167066677930490092955595303847988685417312275070168885719203840 * 1000000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G033082P03LogY * q11EdgeS005G033082P03LogH0)) + ((2 : Rat) * ((q11EdgeS005G033082P03LogY * q11EdgeS005G033082P03LogP6) / ((1 : Rat) - (q11EdgeS005G033082P03LogY ^ 2))))) + ((q11EdgeS005G033082P03LogUp - q11EdgeS005G033082P03LogDown) / q11EdgeS005G033082P03LogDown)) + ((q11EdgeS005G033082P03LogK : Rat) * L2.lo)) = N3.frac (-170020539968506305786579126148306153714069521581776269919678875262363292799478546770587770921791338129228822066867036933880763208311872532345929871838313469657690872350397755403) (373181006629120625501000442258736035594979784308777031131908114215926134140866842584411703611647511688906352799462327285346537003325336972933986193673027584000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (53311572375588660785857206036962290799282826329825290161701159173703733448695263226344529087378215955558050399923189612192362429046476710419140884810432512000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (-500935356670 : Int) * 53311572375588660785857206036962290799282826329825290161701159173703733448695263226344529087378215955558050399923189612192362429046476710419140884810432512000000000000000000000 ≤ (-24288648567158224925937022919734592517708416020534719501756326566153106353406496032327634602280714200675694260991722083772624335118463374016590912328813309685966912906198169891 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (-24288648567158224925937022919734592517708416020534719501756326566153106353406496032327634602280714200675694260991722083772624335118463374016590912328813309685966912906198169891 : Int) * 1099511627776 < ((-500935356670 : Int)+1) * 53311572375588660785857206036962290799282826329825290161701159173703733448695263226344529087378215955558050399923189612192362429046476710419140884810432512000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G033082P03LogY * q11EdgeS005G033082P03LogH0)) - ((2 : Rat) * ((q11EdgeS005G033082P03LogY * q11EdgeS005G033082P03LogP6) / ((1 : Rat) - (q11EdgeS005G033082P03LogY ^ 2))))) + ((q11EdgeS005G033082P03LogK : Rat) * L2.hi))) = N3.frac (-500935356670) 1099511627776 := root129_rdn_cert (-500935356670 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (373181006629120625501000442258736035594979784308777031131908114215926134140866842584411703611647511688906352799462327285346537003325336972933986193673027584000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((-500935356664 : Int)-1) * 373181006629120625501000442258736035594979784308777031131908114215926134140866842584411703611647511688906352799462327285346537003325336972933986193673027584000000000000000000000 < (-170020539968506305786579126148306153714069521581776269919678875262363292799478546770587770921791338129228822066867036933880763208311872532345929871838313469657690872350397755403 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (-170020539968506305786579126148306153714069521581776269919678875262363292799478546770587770921791338129228822066867036933880763208311872532345929871838313469657690872350397755403 : Int) * 1099511627776 ≤ (-500935356664 : Int) * 373181006629120625501000442258736035594979784308777031131908114215926134140866842584411703611647511688906352799462327285346537003325336972933986193673027584000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G033082P03LogY * q11EdgeS005G033082P03LogH0)) + ((2 : Rat) * ((q11EdgeS005G033082P03LogY * q11EdgeS005G033082P03LogP6) / ((1 : Rat) - (q11EdgeS005G033082P03LogY ^ 2))))) + ((q11EdgeS005G033082P03LogUp - q11EdgeS005G033082P03LogDown) / q11EdgeS005G033082P03LogDown)) + ((q11EdgeS005G033082P03LogK : Rat) * L2.lo))) = N3.frac (-500935356664) 1099511627776 := root129_rup_cert (-500935356664 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G033082P03LogPositive.lo = N3.frac (-250467678335) (549755813888) := by simp only [q11EdgeS005G033082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G033082P03LogPositive.hi = N3.frac (-62616919583) (137438953472) := by simp only [q11EdgeS005G033082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (-500935356670 : Int) * 549755813888 = (-250467678335 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G033082P03LogY * q11EdgeS005G033082P03LogH0)) - ((2 : Rat) * ((q11EdgeS005G033082P03LogY * q11EdgeS005G033082P03LogP6) / ((1 : Rat) - (q11EdgeS005G033082P03LogY ^ 2))))) + ((q11EdgeS005G033082P03LogK : Rat) * L2.hi))) = q11EdgeS005G033082P03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (-500935356664 : Int) * 137438953472 = (-62616919583 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G033082P03LogY * q11EdgeS005G033082P03LogH0)) + ((2 : Rat) * ((q11EdgeS005G033082P03LogY * q11EdgeS005G033082P03LogP6) / ((1 : Rat) - (q11EdgeS005G033082P03LogY ^ 2))))) + ((q11EdgeS005G033082P03LogUp - q11EdgeS005G033082P03LogDown) / q11EdgeS005G033082P03LogDown)) + ((q11EdgeS005G033082P03LogK : Rat) * L2.lo))) = q11EdgeS005G033082P03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge65), abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G033082P03LogValue : QI := ⟨((-250467678335 : Rat) / 549755813888), ((-62616919583 : Rat) / 137438953472)⟩
theorem q11EdgeS005G033082P03LogValue_exact : logI q11EdgeS005G033082P03LogArgument = q11EdgeS005G033082P03LogValue := by
  refine q11LogI082_exact q11EdgeS005G033082P03LogArgument q11EdgeS005G033082P03LogK q11EdgeS005G033082P03LogPositive q11EdgeS005G033082P03LogValue q11EdgeS005G033082P03LogK_exact q11EdgeS005G033082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G033082P03LogArgument = N3.frac (1555673221635695351722397838583913456165970241) (2453477595156905703593988271733852391376562500) := by simp only [q11EdgeS005G033082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (2453477595156905703593988271733852391376562500 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 2453477595156905703593988271733852391376562500 < (1555673221635695351722397838583913456165970241 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G033082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G033082P03LogPositive.lo = N3.frac (-250467678335) (549755813888) := by simp only [q11EdgeS005G033082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G033082P03LogPositive.hi = N3.frac (-62616919583) (137438953472) := by simp only [q11EdgeS005G033082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G033082P03LogValue.lo = N3.frac (-250467678335) (549755813888) := by simp only [q11EdgeS005G033082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G033082P03LogValue.hi = N3.frac (-62616919583) (137438953472) := by simp only [q11EdgeS005G033082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-250467678335 : Int) * 549755813888 = (-250467678335 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G033082P03LogPositive.lo = q11EdgeS005G033082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-62616919583 : Int) * 137438953472 = (-62616919583 : Int) * 137438953472 := by decide +kernel
  have hBridge20 : q11EdgeS005G033082P03LogPositive.hi = q11EdgeS005G033082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G033082P03AtanMagnitude : Rat := ((35201914730875482439329 : Rat) / 17790402494487500000000)
def q11EdgeS005G033082P03AtanReduced : Rat := ((17790402494487500000000 : Rat) / 35201914730875482439329)
def q11EdgeS005G033082P03AtanRatio : Rat := ((378890258099517560671 : Rat) / 88194231956238464878658)
def q11EdgeS005G033082P03AtanDown : Rat := ((4723599663 : Rat) / 1099511627776)
def q11EdgeS005G033082P03AtanUp : Rat := ((295224979 : Rat) / 68719476736)
def q11EdgeS005G033082P03AtanIndex : Nat := 2
theorem q11EdgeS005G033082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G033082P03AtanArgument = q11EdgeS005G033082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS005G033082P03AtanArgument = N3.frac (-35201914730875482439329) (17790402494487500000000) := by simp only [q11EdgeS005G033082P03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (17790402494487500000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-35201914730875482439329 : Int) * 1 < (0 : Int) * 17790402494487500000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G033082P03AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G033082P03AtanArgument) = N3.frac (35201914730875482439329) (17790402494487500000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-35201914730875482439329) (17790402494487500000000))
  have hBridge8 : q11EdgeS005G033082P03AtanMagnitude = N3.frac (35201914730875482439329) (17790402494487500000000) := by simp only [q11EdgeS005G033082P03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (17790402494487500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (17790402494487500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (35201914730875482439329 : Int) * 17790402494487500000000 = (35201914730875482439329 : Int) * 17790402494487500000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G033082P03AtanArgument) = q11EdgeS005G033082P03AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G033082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS005G033082P03AtanMagnitude = q11EdgeS005G033082P03AtanReduced := by
  have hBridge1 : q11EdgeS005G033082P03AtanMagnitude = N3.frac (35201914730875482439329) (17790402494487500000000) := by simp only [q11EdgeS005G033082P03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (17790402494487500000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 17790402494487500000000 < (35201914730875482439329 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G033082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (17790402494487500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (35201914730875482439329 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (35201914730875482439329 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 17790402494487500000000 * (35201914730875482439329 : Int) = (17790402494487500000000 : Int) * 1 * (35201914730875482439329 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G033082P03AtanMagnitude) = N3.frac (17790402494487500000000) (35201914730875482439329) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G033082P03AtanReduced = N3.frac (17790402494487500000000) (35201914730875482439329) := by simp only [q11EdgeS005G033082P03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (35201914730875482439329 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (35201914730875482439329 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (17790402494487500000000 : Int) * 35201914730875482439329 = (17790402494487500000000 : Int) * 35201914730875482439329 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G033082P03AtanMagnitude) = q11EdgeS005G033082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G033082P03AtanIndex_exact : atIdx q11EdgeS005G033082P03AtanReduced = q11EdgeS005G033082P03AtanIndex := by
  have hBridge1 : q11EdgeS005G033082P03AtanReduced = N3.frac (17790402494487500000000) (35201914730875482439329) := by simp only [q11EdgeS005G033082P03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (35201914730875482439329 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 35201914730875482439329 ≤ (17790402494487500000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G033082P03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (35201914730875482439329 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 35201914730875482439329 ≤ (17790402494487500000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G033082P03AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (35201914730875482439329 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (17790402494487500000000 : Int) * 8 < (5 : Int) * 35201914730875482439329 := by decide +kernel
  have hBridge37 : q11EdgeS005G033082P03AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G033082P03AtanIndex]
theorem q11EdgeS005G033082P03AtanRatio_exact : (q11EdgeS005G033082P03AtanReduced - (q11EdgeS005G033082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS005G033082P03AtanReduced * ((q11EdgeS005G033082P03AtanIndex : Rat) / 4)) = q11EdgeS005G033082P03AtanRatio := by
  have hBridge1 : q11EdgeS005G033082P03AtanReduced = N3.frac (17790402494487500000000) (35201914730875482439329) := by simp only [q11EdgeS005G033082P03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G033082P03AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G033082P03AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G033082P03AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G033082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (35201914730875482439329 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (70403829461750964878658 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((17790402494487500000000 : Int) * 2 - (1 : Int) * 35201914730875482439329) * (70403829461750964878658 : Int) = (378890258099517560671 : Int) * 35201914730875482439329 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G033082P03AtanReduced - ((q11EdgeS005G033082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (378890258099517560671) (70403829461750964878658) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (35201914730875482439329 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (35201914730875482439329 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (17790402494487500000000 : Int) * (1 : Int) * (35201914730875482439329 : Int) = (8895201247243750000000 : Int) * 35201914730875482439329 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G033082P03AtanReduced * ((q11EdgeS005G033082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (8895201247243750000000) (35201914730875482439329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (35201914730875482439329 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (35201914730875482439329 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 35201914730875482439329 + (8895201247243750000000 : Int) * 1) * (35201914730875482439329 : Int) = (44097115978119232439329 : Int) * 1 * 35201914730875482439329 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G033082P03AtanReduced * ((q11EdgeS005G033082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (44097115978119232439329) (35201914730875482439329) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (70403829461750964878658 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (35201914730875482439329 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (88194231956238464878658 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (44097115978119232439329 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (378890258099517560671 : Int) * 35201914730875482439329 * (88194231956238464878658 : Int) = (378890258099517560671 : Int) * 70403829461750964878658 * (44097115978119232439329 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G033082P03AtanReduced - ((q11EdgeS005G033082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G033082P03AtanReduced * ((q11EdgeS005G033082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (378890258099517560671) (88194231956238464878658) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G033082P03AtanRatio = N3.frac (378890258099517560671) (88194231956238464878658) := by simp only [q11EdgeS005G033082P03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (88194231956238464878658 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (88194231956238464878658 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (378890258099517560671 : Int) * 88194231956238464878658 = (378890258099517560671 : Int) * 88194231956238464878658 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G033082P03AtanReduced - ((q11EdgeS005G033082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G033082P03AtanReduced * ((q11EdgeS005G033082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G033082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G033082P03AtanDown_exact : rdn q11EdgeS005G033082P03AtanRatio = q11EdgeS005G033082P03AtanDown := by
  have hBridge1 : q11EdgeS005G033082P03AtanRatio = N3.frac (378890258099517560671) (88194231956238464878658) := by simp only [q11EdgeS005G033082P03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (88194231956238464878658 : Nat) := by decide +kernel
  have hInt3 : (4723599663 : Int) * 88194231956238464878658 ≤ (378890258099517560671 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (378890258099517560671 : Int) * 1099511627776 < ((4723599663 : Int)+1) * 88194231956238464878658 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G033082P03AtanRatio) = N3.frac (4723599663) 1099511627776 := root129_rdn_cert (4723599663 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G033082P03AtanDown = N3.frac (4723599663) (1099511627776) := by simp only [q11EdgeS005G033082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4723599663 : Int) * 1099511627776 = (4723599663 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G033082P03AtanRatio) = q11EdgeS005G033082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G033082P03AtanUp_exact : rup q11EdgeS005G033082P03AtanRatio = q11EdgeS005G033082P03AtanUp := by
  have hBridge1 : q11EdgeS005G033082P03AtanRatio = N3.frac (378890258099517560671) (88194231956238464878658) := by simp only [q11EdgeS005G033082P03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (88194231956238464878658 : Nat) := by decide +kernel
  have hInt3 : ((4723599664 : Int)-1) * 88194231956238464878658 < (378890258099517560671 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (378890258099517560671 : Int) * 1099511627776 ≤ (4723599664 : Int) * 88194231956238464878658 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G033082P03AtanRatio) = N3.frac (4723599664) 1099511627776 := root129_rup_cert (4723599664 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G033082P03AtanUp = N3.frac (295224979) (68719476736) := by simp only [q11EdgeS005G033082P03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4723599664 : Int) * 68719476736 = (295224979 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G033082P03AtanRatio) = q11EdgeS005G033082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G033082P03AtanH0 : Rat := ((994160086894928756702254888980153633665318991118524981507307670687955890583158770007408048239530088961515683996712652460157 : Rat) / (385 * 2 ^ 400))
def q11EdgeS005G033082P03AtanH1 : Rat := ((822345902331900996118843996942246060632684578023744416686119695567126880860923395931053433989641961 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS005G033082P03AtanH2 : Rat := ((136045430485679205302280102952354183389698488536770508285321969996924138557 : Rat) / (385 * 2 ^ 240))
def q11EdgeS005G033082P03AtanH3 : Rat := ((16076287236321734189372069422347936388237349189831 : Rat) / (77 * 2 ^ 160))
def q11EdgeS005G033082P03AtanH4 : Rat := ((13297983204216934278345815 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G033082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G033082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G033082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G033082P03AtanP1 : Rat := ((22312393776293713569 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G033082P03AtanP2 : Rat := ((497842916028390443793850960748614717761 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G033082P03AtanP3 : Rat := ((11108067181163772797071863866251197195128087596095510999009 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G033082P03AtanP4 : Rat := ((247847569039651018650535747635795598634763376980608141535821796768381688853121 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G033082P03AtanP5 : Rat := ((5530072556909835879820883537816766847986681307204370648822264200300919869235579630762193685698849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G033082P03AtanP6 : Rat := ((123389156501247685225615909351470136032086675188725392255983550588686294682337994879946943924028364735659697198982081 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G033082P03AtanH6_exact : hsum (-q11EdgeS005G033082P03AtanDown ^ 2) 6 0 = q11EdgeS005G033082P03AtanH6 := by
  have hBridge1 : q11EdgeS005G033082P03AtanDown = N3.frac (4723599663) (1099511627776) := by simp only [q11EdgeS005G033082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4723599663 : Int) * (4723599663 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (22312393776293713569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G033082P03AtanDown * q11EdgeS005G033082P03AtanDown) = N3.frac (22312393776293713569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P03AtanDown ^ 2) = (q11EdgeS005G033082P03AtanDown * q11EdgeS005G033082P03AtanDown) := pow_two q11EdgeS005G033082P03AtanDown
  have hBridge8 : (q11EdgeS005G033082P03AtanDown ^ 2) = N3.frac (22312393776293713569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G033082P03AtanDown ^ 2)) = N3.frac (-22312393776293713569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (22312393776293713569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G033082P03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G033082P03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G033082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G033082P03AtanH5_exact : hsum (-q11EdgeS005G033082P03AtanDown ^ 2) 5 1 = q11EdgeS005G033082P03AtanH5 := by
  have hBridge1 : q11EdgeS005G033082P03AtanDown = N3.frac (4723599663) (1099511627776) := by simp only [q11EdgeS005G033082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4723599663 : Int) * (4723599663 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (22312393776293713569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G033082P03AtanDown * q11EdgeS005G033082P03AtanDown) = N3.frac (22312393776293713569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P03AtanDown ^ 2) = (q11EdgeS005G033082P03AtanDown * q11EdgeS005G033082P03AtanDown) := pow_two q11EdgeS005G033082P03AtanDown
  have hBridge8 : (q11EdgeS005G033082P03AtanDown ^ 2) = N3.frac (22312393776293713569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G033082P03AtanDown ^ 2)) = N3.frac (-22312393776293713569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (22312393776293713569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G033082P03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G033082P03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G033082P03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G033082P03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-22312393776293713569 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G033082P03AtanDown ^ 2)) * q11EdgeS005G033082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G033082P03AtanDown ^ 2)) * q11EdgeS005G033082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G033082P03AtanDown ^ 2)) * q11EdgeS005G033082P03AtanH6)) = q11EdgeS005G033082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G033082P03AtanDown ^ 2) 5 0 q11EdgeS005G033082P03AtanH6 q11EdgeS005G033082P03AtanH5 q11EdgeS005G033082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_a41ca738e07454e9 : q11EdgeS005G033082P03AtanH4 = N3.frac (13297983204216934278345815) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G033082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082P03AtanH4_exact : hsum (-q11EdgeS005G033082P03AtanDown ^ 2) 4 2 = q11EdgeS005G033082P03AtanH4 := by
  have hBridge1 : q11EdgeS005G033082P03AtanDown = N3.frac (4723599663) (1099511627776) := by simp only [q11EdgeS005G033082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4723599663 : Int) * (4723599663 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (22312393776293713569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G033082P03AtanDown * q11EdgeS005G033082P03AtanDown) = N3.frac (22312393776293713569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P03AtanDown ^ 2) = (q11EdgeS005G033082P03AtanDown * q11EdgeS005G033082P03AtanDown) := pow_two q11EdgeS005G033082P03AtanDown
  have hBridge8 : (q11EdgeS005G033082P03AtanDown ^ 2) = N3.frac (22312393776293713569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G033082P03AtanDown ^ 2)) = N3.frac (-22312393776293713569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (22312393776293713569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G033082P03AtanH4 = N3.frac (13297983204216934278345815) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a41ca738e07454e9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G033082P03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G033082P03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-22312393776293713569 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-22312393776293713569 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G033082P03AtanDown ^ 2)) * q11EdgeS005G033082P03AtanH5) = N3.frac (-22312393776293713569) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-22312393776293713569 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13297983204216934278345815 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G033082P03AtanDown ^ 2)) * q11EdgeS005G033082P03AtanH5)) = N3.frac (13297983204216934278345815) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13297983204216934278345815 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13297983204216934278345815 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G033082P03AtanDown ^ 2)) * q11EdgeS005G033082P03AtanH5)) = q11EdgeS005G033082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G033082P03AtanDown ^ 2) 4 1 q11EdgeS005G033082P03AtanH5 q11EdgeS005G033082P03AtanH4 q11EdgeS005G033082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_dde2ae8f2d1d8c35 : q11EdgeS005G033082P03AtanH3 = N3.frac (16076287236321734189372069422347936388237349189831) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G033082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082P03AtanH3_exact : hsum (-q11EdgeS005G033082P03AtanDown ^ 2) 3 3 = q11EdgeS005G033082P03AtanH3 := by
  have hBridge1 : q11EdgeS005G033082P03AtanDown = N3.frac (4723599663) (1099511627776) := by simp only [q11EdgeS005G033082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4723599663 : Int) * (4723599663 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (22312393776293713569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G033082P03AtanDown * q11EdgeS005G033082P03AtanDown) = N3.frac (22312393776293713569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P03AtanDown ^ 2) = (q11EdgeS005G033082P03AtanDown * q11EdgeS005G033082P03AtanDown) := pow_two q11EdgeS005G033082P03AtanDown
  have hBridge8 : (q11EdgeS005G033082P03AtanDown ^ 2) = N3.frac (22312393776293713569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G033082P03AtanDown ^ 2)) = N3.frac (-22312393776293713569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (22312393776293713569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G033082P03AtanH3 = N3.frac (16076287236321734189372069422347936388237349189831) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_dde2ae8f2d1d8c35
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G033082P03AtanH4 = N3.frac (13297983204216934278345815) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a41ca738e07454e9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-22312393776293713569 : Int) * (13297983204216934278345815 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-32967759742558695494819647310975425415540415 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G033082P03AtanDown ^ 2)) * q11EdgeS005G033082P03AtanH4) = N3.frac (-32967759742558695494819647310975425415540415) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-32967759742558695494819647310975425415540415 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16076287236321734189372069422347936388237349189831 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G033082P03AtanDown ^ 2)) * q11EdgeS005G033082P03AtanH4)) = N3.frac (16076287236321734189372069422347936388237349189831) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16076287236321734189372069422347936388237349189831 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16076287236321734189372069422347936388237349189831 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G033082P03AtanDown ^ 2)) * q11EdgeS005G033082P03AtanH4)) = q11EdgeS005G033082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G033082P03AtanDown ^ 2) 3 2 q11EdgeS005G033082P03AtanH4 q11EdgeS005G033082P03AtanH3 q11EdgeS005G033082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_3a4bd4dd22b1e978 : q11EdgeS005G033082P03AtanH2 = N3.frac (136045430485679205302280102952354183389698488536770508285321969996924138557) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G033082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082P03AtanH2_exact : hsum (-q11EdgeS005G033082P03AtanDown ^ 2) 2 4 = q11EdgeS005G033082P03AtanH2 := by
  have hBridge1 : q11EdgeS005G033082P03AtanDown = N3.frac (4723599663) (1099511627776) := by simp only [q11EdgeS005G033082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4723599663 : Int) * (4723599663 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (22312393776293713569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G033082P03AtanDown * q11EdgeS005G033082P03AtanDown) = N3.frac (22312393776293713569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P03AtanDown ^ 2) = (q11EdgeS005G033082P03AtanDown * q11EdgeS005G033082P03AtanDown) := pow_two q11EdgeS005G033082P03AtanDown
  have hBridge8 : (q11EdgeS005G033082P03AtanDown ^ 2) = N3.frac (22312393776293713569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G033082P03AtanDown ^ 2)) = N3.frac (-22312393776293713569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (22312393776293713569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G033082P03AtanH2 = N3.frac (136045430485679205302280102952354183389698488536770508285321969996924138557) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3a4bd4dd22b1e978
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G033082P03AtanH3 = N3.frac (16076287236321734189372069422347936388237349189831) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_dde2ae8f2d1d8c35
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-22312393776293713569 : Int) * (16076287236321734189372069422347936388237349189831 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-358700451277615126760920970108465803554304530430298008341500521516839 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G033082P03AtanDown ^ 2)) * q11EdgeS005G033082P03AtanH3) = N3.frac (-358700451277615126760920970108465803554304530430298008341500521516839) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-358700451277615126760920970108465803554304530430298008341500521516839 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (136045430485679205302280102952354183389698488536770508285321969996924138557 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G033082P03AtanDown ^ 2)) * q11EdgeS005G033082P03AtanH3)) = N3.frac (136045430485679205302280102952354183389698488536770508285321969996924138557) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (136045430485679205302280102952354183389698488536770508285321969996924138557 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (136045430485679205302280102952354183389698488536770508285321969996924138557 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G033082P03AtanDown ^ 2)) * q11EdgeS005G033082P03AtanH3)) = q11EdgeS005G033082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G033082P03AtanDown ^ 2) 2 3 q11EdgeS005G033082P03AtanH3 q11EdgeS005G033082P03AtanH2 q11EdgeS005G033082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_33ebaedfb67946a2 : q11EdgeS005G033082P03AtanH1 = N3.frac (822345902331900996118843996942246060632684578023744416686119695567126880860923395931053433989641961) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G033082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082P03AtanH1_exact : hsum (-q11EdgeS005G033082P03AtanDown ^ 2) 1 5 = q11EdgeS005G033082P03AtanH1 := by
  have hBridge1 : q11EdgeS005G033082P03AtanDown = N3.frac (4723599663) (1099511627776) := by simp only [q11EdgeS005G033082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4723599663 : Int) * (4723599663 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (22312393776293713569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G033082P03AtanDown * q11EdgeS005G033082P03AtanDown) = N3.frac (22312393776293713569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P03AtanDown ^ 2) = (q11EdgeS005G033082P03AtanDown * q11EdgeS005G033082P03AtanDown) := pow_two q11EdgeS005G033082P03AtanDown
  have hBridge8 : (q11EdgeS005G033082P03AtanDown ^ 2) = N3.frac (22312393776293713569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G033082P03AtanDown ^ 2)) = N3.frac (-22312393776293713569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (22312393776293713569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G033082P03AtanH1 = N3.frac (822345902331900996118843996942246060632684578023744416686119695567126880860923395931053433989641961) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_33ebaedfb67946a2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G033082P03AtanH2 = N3.frac (136045430485679205302280102952354183389698488536770508285321969996924138557) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3a4bd4dd22b1e978
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-22312393776293713569 : Int) * (136045430485679205302280102952354183389698488536770508285321969996924138557 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-3035499216461867746453311010501163118887694522299914497107814809237854874405275928989826979933 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G033082P03AtanDown ^ 2)) * q11EdgeS005G033082P03AtanH2) = N3.frac (-3035499216461867746453311010501163118887694522299914497107814809237854874405275928989826979933) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-3035499216461867746453311010501163118887694522299914497107814809237854874405275928989826979933 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (822345902331900996118843996942246060632684578023744416686119695567126880860923395931053433989641961 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G033082P03AtanDown ^ 2)) * q11EdgeS005G033082P03AtanH2)) = N3.frac (822345902331900996118843996942246060632684578023744416686119695567126880860923395931053433989641961) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (822345902331900996118843996942246060632684578023744416686119695567126880860923395931053433989641961 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (822345902331900996118843996942246060632684578023744416686119695567126880860923395931053433989641961 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G033082P03AtanDown ^ 2)) * q11EdgeS005G033082P03AtanH2)) = q11EdgeS005G033082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G033082P03AtanDown ^ 2) 1 4 q11EdgeS005G033082P03AtanH2 q11EdgeS005G033082P03AtanH1 q11EdgeS005G033082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_6ce7cf090dc0d8c9 : q11EdgeS005G033082P03AtanH0 = N3.frac (994160086894928756702254888980153633665318991118524981507307670687955890583158770007408048239530088961515683996712652460157) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G033082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082P03AtanH0_exact : hsum (-q11EdgeS005G033082P03AtanDown ^ 2) 0 6 = q11EdgeS005G033082P03AtanH0 := by
  have hBridge1 : q11EdgeS005G033082P03AtanDown = N3.frac (4723599663) (1099511627776) := by simp only [q11EdgeS005G033082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4723599663 : Int) * (4723599663 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (22312393776293713569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G033082P03AtanDown * q11EdgeS005G033082P03AtanDown) = N3.frac (22312393776293713569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P03AtanDown ^ 2) = (q11EdgeS005G033082P03AtanDown * q11EdgeS005G033082P03AtanDown) := pow_two q11EdgeS005G033082P03AtanDown
  have hBridge8 : (q11EdgeS005G033082P03AtanDown ^ 2) = N3.frac (22312393776293713569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G033082P03AtanDown ^ 2)) = N3.frac (-22312393776293713569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (22312393776293713569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G033082P03AtanH0 = N3.frac (994160086894928756702254888980153633665318991118524981507307670687955890583158770007408048239530088961515683996712652460157) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6ce7cf090dc0d8c9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G033082P03AtanH1 = N3.frac (822345902331900996118843996942246060632684578023744416686119695567126880860923395931053433989641961) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_33ebaedfb67946a2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-22312393776293713569 : Int) * (822345902331900996118843996942246060632684578023744416686119695567126880860923395931053433989641961 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-6116168531050315273992241005937951617739120726070932496181580193443893325089925005412773322976141307037212795132489603 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G033082P03AtanDown ^ 2)) * q11EdgeS005G033082P03AtanH1) = N3.frac (-6116168531050315273992241005937951617739120726070932496181580193443893325089925005412773322976141307037212795132489603) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-6116168531050315273992241005937951617739120726070932496181580193443893325089925005412773322976141307037212795132489603 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (994160086894928756702254888980153633665318991118524981507307670687955890583158770007408048239530088961515683996712652460157 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G033082P03AtanDown ^ 2)) * q11EdgeS005G033082P03AtanH1)) = N3.frac (994160086894928756702254888980153633665318991118524981507307670687955890583158770007408048239530088961515683996712652460157) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (994160086894928756702254888980153633665318991118524981507307670687955890583158770007408048239530088961515683996712652460157 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (994160086894928756702254888980153633665318991118524981507307670687955890583158770007408048239530088961515683996712652460157 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G033082P03AtanDown ^ 2)) * q11EdgeS005G033082P03AtanH1)) = q11EdgeS005G033082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G033082P03AtanDown ^ 2) 0 5 q11EdgeS005G033082P03AtanH1 q11EdgeS005G033082P03AtanH0 q11EdgeS005G033082P03AtanH1_exact hBridge33
theorem q11EdgeS005G033082P03AtanP0_exact : (q11EdgeS005G033082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G033082P03AtanP0 := by
  have hBridge1 : q11EdgeS005G033082P03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G033082P03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G033082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_1f5220d07c05b394 : q11EdgeS005G033082P03AtanP1 = N3.frac (22312393776293713569) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G033082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082P03AtanP1_exact : (q11EdgeS005G033082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G033082P03AtanP1 := by
  have hBridge1 : q11EdgeS005G033082P03AtanP1 = N3.frac (22312393776293713569) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1f5220d07c05b394
  have hBridge2 : q11EdgeS005G033082P03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G033082P03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G033082P03AtanDown = N3.frac (4723599663) (1099511627776) := by simp only [q11EdgeS005G033082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4723599663 : Int) * (4723599663 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (22312393776293713569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G033082P03AtanDown * q11EdgeS005G033082P03AtanDown) = N3.frac (22312393776293713569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082P03AtanDown ^ 2) = (q11EdgeS005G033082P03AtanDown * q11EdgeS005G033082P03AtanDown) := pow_two q11EdgeS005G033082P03AtanDown
  have hBridge10 : (q11EdgeS005G033082P03AtanDown ^ 2) = N3.frac (22312393776293713569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (22312393776293713569 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (22312393776293713569 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G033082P03AtanP0 * (q11EdgeS005G033082P03AtanDown ^ 2)) = N3.frac (22312393776293713569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (22312393776293713569 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (22312393776293713569 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G033082P03AtanP0 * (q11EdgeS005G033082P03AtanDown ^ 2)) = q11EdgeS005G033082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082P03AtanDown ^ 2) 0 q11EdgeS005G033082P03AtanP0 q11EdgeS005G033082P03AtanP1 q11EdgeS005G033082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ef58d6ec586fe6bc : q11EdgeS005G033082P03AtanP2 = N3.frac (497842916028390443793850960748614717761) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G033082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082P03AtanP2_exact : (q11EdgeS005G033082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G033082P03AtanP2 := by
  have hBridge1 : q11EdgeS005G033082P03AtanP2 = N3.frac (497842916028390443793850960748614717761) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ef58d6ec586fe6bc
  have hBridge2 : q11EdgeS005G033082P03AtanP1 = N3.frac (22312393776293713569) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1f5220d07c05b394
  have hBridge3 : q11EdgeS005G033082P03AtanDown = N3.frac (4723599663) (1099511627776) := by simp only [q11EdgeS005G033082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4723599663 : Int) * (4723599663 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (22312393776293713569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G033082P03AtanDown * q11EdgeS005G033082P03AtanDown) = N3.frac (22312393776293713569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082P03AtanDown ^ 2) = (q11EdgeS005G033082P03AtanDown * q11EdgeS005G033082P03AtanDown) := pow_two q11EdgeS005G033082P03AtanDown
  have hBridge10 : (q11EdgeS005G033082P03AtanDown ^ 2) = N3.frac (22312393776293713569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (22312393776293713569 : Int) * (22312393776293713569 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (497842916028390443793850960748614717761 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G033082P03AtanP1 * (q11EdgeS005G033082P03AtanDown ^ 2)) = N3.frac (497842916028390443793850960748614717761) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (497842916028390443793850960748614717761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (497842916028390443793850960748614717761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G033082P03AtanP1 * (q11EdgeS005G033082P03AtanDown ^ 2)) = q11EdgeS005G033082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082P03AtanDown ^ 2) 1 q11EdgeS005G033082P03AtanP1 q11EdgeS005G033082P03AtanP2 q11EdgeS005G033082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_61de55234b1af0bb : q11EdgeS005G033082P03AtanP3 = N3.frac (11108067181163772797071863866251197195128087596095510999009) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G033082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082P03AtanP3_exact : (q11EdgeS005G033082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G033082P03AtanP3 := by
  have hBridge1 : q11EdgeS005G033082P03AtanP3 = N3.frac (11108067181163772797071863866251197195128087596095510999009) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_61de55234b1af0bb
  have hBridge2 : q11EdgeS005G033082P03AtanP2 = N3.frac (497842916028390443793850960748614717761) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ef58d6ec586fe6bc
  have hBridge3 : q11EdgeS005G033082P03AtanDown = N3.frac (4723599663) (1099511627776) := by simp only [q11EdgeS005G033082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4723599663 : Int) * (4723599663 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (22312393776293713569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G033082P03AtanDown * q11EdgeS005G033082P03AtanDown) = N3.frac (22312393776293713569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082P03AtanDown ^ 2) = (q11EdgeS005G033082P03AtanDown * q11EdgeS005G033082P03AtanDown) := pow_two q11EdgeS005G033082P03AtanDown
  have hBridge10 : (q11EdgeS005G033082P03AtanDown ^ 2) = N3.frac (22312393776293713569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (497842916028390443793850960748614717761 : Int) * (22312393776293713569 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (11108067181163772797071863866251197195128087596095510999009 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G033082P03AtanP2 * (q11EdgeS005G033082P03AtanDown ^ 2)) = N3.frac (11108067181163772797071863866251197195128087596095510999009) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11108067181163772797071863866251197195128087596095510999009 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (11108067181163772797071863866251197195128087596095510999009 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G033082P03AtanP2 * (q11EdgeS005G033082P03AtanDown ^ 2)) = q11EdgeS005G033082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082P03AtanDown ^ 2) 2 q11EdgeS005G033082P03AtanP2 q11EdgeS005G033082P03AtanP3 q11EdgeS005G033082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f8296db68708bfd8 : q11EdgeS005G033082P03AtanP4 = N3.frac (247847569039651018650535747635795598634763376980608141535821796768381688853121) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G033082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082P03AtanP4_exact : (q11EdgeS005G033082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G033082P03AtanP4 := by
  have hBridge1 : q11EdgeS005G033082P03AtanP4 = N3.frac (247847569039651018650535747635795598634763376980608141535821796768381688853121) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f8296db68708bfd8
  have hBridge2 : q11EdgeS005G033082P03AtanP3 = N3.frac (11108067181163772797071863866251197195128087596095510999009) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_61de55234b1af0bb
  have hBridge3 : q11EdgeS005G033082P03AtanDown = N3.frac (4723599663) (1099511627776) := by simp only [q11EdgeS005G033082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4723599663 : Int) * (4723599663 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (22312393776293713569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G033082P03AtanDown * q11EdgeS005G033082P03AtanDown) = N3.frac (22312393776293713569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082P03AtanDown ^ 2) = (q11EdgeS005G033082P03AtanDown * q11EdgeS005G033082P03AtanDown) := pow_two q11EdgeS005G033082P03AtanDown
  have hBridge10 : (q11EdgeS005G033082P03AtanDown ^ 2) = N3.frac (22312393776293713569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11108067181163772797071863866251197195128087596095510999009 : Int) * (22312393776293713569 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (247847569039651018650535747635795598634763376980608141535821796768381688853121 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G033082P03AtanP3 * (q11EdgeS005G033082P03AtanDown ^ 2)) = N3.frac (247847569039651018650535747635795598634763376980608141535821796768381688853121) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (247847569039651018650535747635795598634763376980608141535821796768381688853121 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (247847569039651018650535747635795598634763376980608141535821796768381688853121 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G033082P03AtanP3 * (q11EdgeS005G033082P03AtanDown ^ 2)) = q11EdgeS005G033082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082P03AtanDown ^ 2) 3 q11EdgeS005G033082P03AtanP3 q11EdgeS005G033082P03AtanP4 q11EdgeS005G033082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_77ae95780547c536 : q11EdgeS005G033082P03AtanP5 = N3.frac (5530072556909835879820883537816766847986681307204370648822264200300919869235579630762193685698849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G033082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082P03AtanP5_exact : (q11EdgeS005G033082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G033082P03AtanP5 := by
  have hBridge1 : q11EdgeS005G033082P03AtanP5 = N3.frac (5530072556909835879820883537816766847986681307204370648822264200300919869235579630762193685698849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_77ae95780547c536
  have hBridge2 : q11EdgeS005G033082P03AtanP4 = N3.frac (247847569039651018650535747635795598634763376980608141535821796768381688853121) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f8296db68708bfd8
  have hBridge3 : q11EdgeS005G033082P03AtanDown = N3.frac (4723599663) (1099511627776) := by simp only [q11EdgeS005G033082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4723599663 : Int) * (4723599663 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (22312393776293713569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G033082P03AtanDown * q11EdgeS005G033082P03AtanDown) = N3.frac (22312393776293713569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082P03AtanDown ^ 2) = (q11EdgeS005G033082P03AtanDown * q11EdgeS005G033082P03AtanDown) := pow_two q11EdgeS005G033082P03AtanDown
  have hBridge10 : (q11EdgeS005G033082P03AtanDown ^ 2) = N3.frac (22312393776293713569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (247847569039651018650535747635795598634763376980608141535821796768381688853121 : Int) * (22312393776293713569 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (5530072556909835879820883537816766847986681307204370648822264200300919869235579630762193685698849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G033082P03AtanP4 * (q11EdgeS005G033082P03AtanDown ^ 2)) = N3.frac (5530072556909835879820883537816766847986681307204370648822264200300919869235579630762193685698849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5530072556909835879820883537816766847986681307204370648822264200300919869235579630762193685698849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (5530072556909835879820883537816766847986681307204370648822264200300919869235579630762193685698849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G033082P03AtanP4 * (q11EdgeS005G033082P03AtanDown ^ 2)) = q11EdgeS005G033082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082P03AtanDown ^ 2) 4 q11EdgeS005G033082P03AtanP4 q11EdgeS005G033082P03AtanP5 q11EdgeS005G033082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_119f46c84bbdb462 : q11EdgeS005G033082P03AtanP6 = N3.frac (123389156501247685225615909351470136032086675188725392255983550588686294682337994879946943924028364735659697198982081) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G033082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082P03AtanP6_exact : (q11EdgeS005G033082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G033082P03AtanP6 := by
  have hBridge1 : q11EdgeS005G033082P03AtanP6 = N3.frac (123389156501247685225615909351470136032086675188725392255983550588686294682337994879946943924028364735659697198982081) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_119f46c84bbdb462
  have hBridge2 : q11EdgeS005G033082P03AtanP5 = N3.frac (5530072556909835879820883537816766847986681307204370648822264200300919869235579630762193685698849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_77ae95780547c536
  have hBridge3 : q11EdgeS005G033082P03AtanDown = N3.frac (4723599663) (1099511627776) := by simp only [q11EdgeS005G033082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4723599663 : Int) * (4723599663 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (22312393776293713569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G033082P03AtanDown * q11EdgeS005G033082P03AtanDown) = N3.frac (22312393776293713569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082P03AtanDown ^ 2) = (q11EdgeS005G033082P03AtanDown * q11EdgeS005G033082P03AtanDown) := pow_two q11EdgeS005G033082P03AtanDown
  have hBridge10 : (q11EdgeS005G033082P03AtanDown ^ 2) = N3.frac (22312393776293713569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5530072556909835879820883537816766847986681307204370648822264200300919869235579630762193685698849 : Int) * (22312393776293713569 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (123389156501247685225615909351470136032086675188725392255983550588686294682337994879946943924028364735659697198982081 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G033082P03AtanP5 * (q11EdgeS005G033082P03AtanDown ^ 2)) = N3.frac (123389156501247685225615909351470136032086675188725392255983550588686294682337994879946943924028364735659697198982081) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (123389156501247685225615909351470136032086675188725392255983550588686294682337994879946943924028364735659697198982081 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (123389156501247685225615909351470136032086675188725392255983550588686294682337994879946943924028364735659697198982081 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G033082P03AtanP5 * (q11EdgeS005G033082P03AtanDown ^ 2)) = q11EdgeS005G033082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082P03AtanDown ^ 2) 5 q11EdgeS005G033082P03AtanP5 q11EdgeS005G033082P03AtanP6 q11EdgeS005G033082P03AtanP5_exact hBridge19
def q11EdgeS005G033082P03AtanSeries : QI := ⟨((73802727411736313460282396590468218574008577606007852318259201740845313820183895203526970950914569034191154077046412202518182082005900853908205443271126081553 : Rat) / (5005 * 2 ^ 520)), ((73802727427360664954613937708981900262235078791538248051350015370894505560712236124000026045773282845568073435094946087309435846173826459107324538580180213743 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS005G033082P03AtanShifted : QI := ⟨((766647090764039530228153819700249602352762259093586053700186456440771676960513622323349596277395589051222100160086691749915851721747055254464146285374626673989013681372993857 : Rat) / (477313995361328125 * 2 ^ 520)), ((153329418153105916900571382402860256249741918446510171522265905627385021837864175913627074042758463286048055149716080718845740873971014186048259418937839325454292423351139059 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS005G033082P03AtanPositive : QI := ⟨((361367759146016237098827920438593042793134366307532640875240368298673137144018083033230835906127922302544763205791765823603797247356365711887379958364714988845372459585438989 : Rat) / (95462799072265625 * 2 ^ 520)), ((1806838795731571239777034354503276987891327171892939075165767059909741887584579609059600528292539036965337375023498116115601932811919063312914616785644223093625265373602309823 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS005G033082P03AtanValue : QI := ⟨((-1212599318289 : Rat) / 1099511627776), ((-1212599318287 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_e3aa716000a4c3d3 : q11EdgeS005G033082P03AtanSeries.lo = N3.frac (73802727411736313460282396590468218574008577606007852318259201740845313820183895203526970950914569034191154077046412202518182082005900853908205443271126081553) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G033082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_dbf8fa1472a02682 : q11EdgeS005G033082P03AtanSeries.hi = N3.frac (73802727427360664954613937708981900262235078791538248051350015370894505560712236124000026045773282845568073435094946087309435846173826459107324538580180213743) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G033082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082P03AtanSeries_exact : atser q11EdgeS005G033082P03AtanRatio = q11EdgeS005G033082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G033082P03AtanRatio q11EdgeS005G033082P03AtanDown q11EdgeS005G033082P03AtanUp q11EdgeS005G033082P03AtanH0 q11EdgeS005G033082P03AtanP6 q11EdgeS005G033082P03AtanSeries
    q11EdgeS005G033082P03AtanDown_exact q11EdgeS005G033082P03AtanUp_exact q11EdgeS005G033082P03AtanH0_exact q11EdgeS005G033082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G033082P03AtanDown = N3.frac (4723599663) (1099511627776) := by simp only [q11EdgeS005G033082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G033082P03AtanUp = N3.frac (295224979) (68719476736) := by simp only [q11EdgeS005G033082P03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G033082P03AtanH0 = N3.frac (994160086894928756702254888980153633665318991118524981507307670687955890583158770007408048239530088961515683996712652460157) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6ce7cf090dc0d8c9
  have hBridge7 : q11EdgeS005G033082P03AtanP6 = N3.frac (123389156501247685225615909351470136032086675188725392255983550588686294682337994879946943924028364735659697198982081) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_119f46c84bbdb462
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (4723599663 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G033082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (4723599663 : Int) * (994160086894928756702254888980153633665318991118524981507307670687955890583158770007408048239530088961515683996712652460157 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (4696014251424936191567780184926756117669726241234964595704999745298943422917473639482487164167732071496975504896086378268633726127091 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G033082P03AtanDown * q11EdgeS005G033082P03AtanH0) = N3.frac (4696014251424936191567780184926756117669726241234964595704999745298943422917473639482487164167732071496975504896086378268633726127091) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (4723599663 : Int) * (123389156501247685225615909351470136032086675188725392255983550588686294682337994879946943924028364735659697198982081 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (582840978067147825011249388380042883115728776108253724259906709294262033174210444667013109777420281267803229771793801754638703 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G033082P03AtanDown * q11EdgeS005G033082P03AtanP6) = N3.frac (582840978067147825011249388380042883115728776108253724259906709294262033174210444667013109777420281267803229771793801754638703) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (582840978067147825011249388380042883115728776108253724259906709294262033174210444667013109777420281267803229771793801754638703 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (582840978067147825011249388380042883115728776108253724259906709294262033174210444667013109777420281267803229771793801754638703 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G033082P03AtanDown * q11EdgeS005G033082P03AtanP6) / (13 : Rat)) = N3.frac (582840978067147825011249388380042883115728776108253724259906709294262033174210444667013109777420281267803229771793801754638703) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((4696014251424936191567780184926756117669726241234964595704999745298943422917473639482487164167732071496975504896086378268633726127091 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (582840978067147825011249388380042883115728776108253724259906709294262033174210444667013109777420281267803229771793801754638703 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (73802727411736313460282396590468218574008577606007852318259201740845313820183895203526970950914569034191154077046412202518182082005900853908205443271126081553 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G033082P03AtanDown * q11EdgeS005G033082P03AtanH0) - ((q11EdgeS005G033082P03AtanDown * q11EdgeS005G033082P03AtanP6) / (13 : Rat))) = N3.frac (73802727411736313460282396590468218574008577606007852318259201740845313820183895203526970950914569034191154077046412202518182082005900853908205443271126081553) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((4696014251424936191567780184926756117669726241234964595704999745298943422917473639482487164167732071496975504896086378268633726127091 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (582840978067147825011249388380042883115728776108253724259906709294262033174210444667013109777420281267803229771793801754638703 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (73802727411736313460282396590917006127120281431266514347311834760844424977787250571207099117071150799735296119440012297046795698582109340832486670622197882863 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G033082P03AtanDown * q11EdgeS005G033082P03AtanH0) + ((q11EdgeS005G033082P03AtanDown * q11EdgeS005G033082P03AtanP6) / (13 : Rat))) = N3.frac (73802727411736313460282396590917006127120281431266514347311834760844424977787250571207099117071150799735296119440012297046795698582109340832486670622197882863) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((295224979 : Int) * 1099511627776 - (4723599663 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G033082P03AtanUp - q11EdgeS005G033082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((73802727411736313460282396590917006127120281431266514347311834760844424977787250571207099117071150799735296119440012297046795698582109340832486670622197882863 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (73802727427360664954613937708981900262235078791538248051350015370894505560712236124000026045773282845568073435094946087309435846173826459107324538580180213743 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G033082P03AtanDown * q11EdgeS005G033082P03AtanH0) + ((q11EdgeS005G033082P03AtanDown * q11EdgeS005G033082P03AtanP6) / (13 : Rat))) + (q11EdgeS005G033082P03AtanUp - q11EdgeS005G033082P03AtanDown)) = N3.frac (73802727427360664954613937708981900262235078791538248051350015370894505560712236124000026045773282845568073435094946087309435846173826459107324538580180213743) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G033082P03AtanSeries.lo = N3.frac (73802727411736313460282396590468218574008577606007852318259201740845313820183895203526970950914569034191154077046412202518182082005900853908205443271126081553) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e3aa716000a4c3d3
  have hBridge52 : q11EdgeS005G033082P03AtanSeries.hi = N3.frac (73802727427360664954613937708981900262235078791538248051350015370894505560712236124000026045773282845568073435094946087309435846173826459107324538580180213743) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dbf8fa1472a02682
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (73802727411736313460282396590468218574008577606007852318259201740845313820183895203526970950914569034191154077046412202518182082005900853908205443271126081553 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (73802727411736313460282396590468218574008577606007852318259201740845313820183895203526970950914569034191154077046412202518182082005900853908205443271126081553 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G033082P03AtanDown * q11EdgeS005G033082P03AtanH0) - ((q11EdgeS005G033082P03AtanDown * q11EdgeS005G033082P03AtanP6) / (13 : Rat))) = q11EdgeS005G033082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (73802727427360664954613937708981900262235078791538248051350015370894505560712236124000026045773282845568073435094946087309435846173826459107324538580180213743 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (73802727427360664954613937708981900262235078791538248051350015370894505560712236124000026045773282845568073435094946087309435846173826459107324538580180213743 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G033082P03AtanDown * q11EdgeS005G033082P03AtanH0) + ((q11EdgeS005G033082P03AtanDown * q11EdgeS005G033082P03AtanP6) / (13 : Rat))) + (q11EdgeS005G033082P03AtanUp - q11EdgeS005G033082P03AtanDown)) = q11EdgeS005G033082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_0bf7126eb70aa298 : q11EdgeS005G033082P03AtanShifted.lo = N3.frac (766647090764039530228153819700249602352762259093586053700186456440771676960513622323349596277395589051222100160086691749915851721747055254464146285374626673989013681372993857) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G033082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2eea3d5114999322 : q11EdgeS005G033082P03AtanShifted.hi = N3.frac (153329418153105916900571382402860256249741918446510171522265905627385021837864175913627074042758463286048055149716080718845740873971014186048259418937839325454292423351139059) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G033082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082P03AtanShifted_exact : atanS q11EdgeS005G033082P03AtanReduced = q11EdgeS005G033082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G033082P03AtanReduced q11EdgeS005G033082P03AtanRatio q11EdgeS005G033082P03AtanIndex q11EdgeS005G033082P03AtanSeries q11EdgeS005G033082P03AtanShifted
    q11EdgeS005G033082P03AtanIndex_exact q11EdgeS005G033082P03AtanRatio_exact q11EdgeS005G033082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G033082P03AtanSeries.lo = N3.frac (73802727411736313460282396590468218574008577606007852318259201740845313820183895203526970950914569034191154077046412202518182082005900853908205443271126081553) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e3aa716000a4c3d3
  have hBridge9 : q11EdgeS005G033082P03AtanSeries.hi = N3.frac (73802727427360664954613937708981900262235078791538248051350015370894505560712236124000026045773282845568073435094946087309435846173826459107324538580180213743) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dbf8fa1472a02682
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((463647609000806116214 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (73802727411736313460282396590468218574008577606007852318259201740845313820183895203526970950914569034191154077046412202518182082005900853908205443271126081553 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (766647090764039530228153819700249602352762259093586053700186456440771676960513622323349596277395589051222100160086691749915851721747055254464146285374626673989013681372993857 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G033082P03AtanSeries.lo) = N3.frac (766647090764039530228153819700249602352762259093586053700186456440771676960513622323349596277395589051222100160086691749915851721747055254464146285374626673989013681372993857) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt18 : ((463647609000806116215 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (73802727427360664954613937708981900262235078791538248051350015370894505560712236124000026045773282845568073435094946087309435846173826459107324538580180213743 : Int) * 1000000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (153329418153105916900571382402860256249741918446510171522265905627385021837864175913627074042758463286048055149716080718845740873971014186048259418937839325454292423351139059 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G033082P03AtanSeries.hi) = N3.frac (153329418153105916900571382402860256249741918446510171522265905627385021837864175913627074042758463286048055149716080718845740873971014186048259418937839325454292423351139059) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G033082P03AtanShifted.lo = N3.frac (766647090764039530228153819700249602352762259093586053700186456440771676960513622323349596277395589051222100160086691749915851721747055254464146285374626673989013681372993857) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0bf7126eb70aa298
  have hBridge21 : q11EdgeS005G033082P03AtanShifted.hi = N3.frac (153329418153105916900571382402860256249741918446510171522265905627385021837864175913627074042758463286048055149716080718845740873971014186048259418937839325454292423351139059) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2eea3d5114999322
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (766647090764039530228153819700249602352762259093586053700186456440771676960513622323349596277395589051222100160086691749915851721747055254464146285374626673989013681372993857 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (766647090764039530228153819700249602352762259093586053700186456440771676960513622323349596277395589051222100160086691749915851721747055254464146285374626673989013681372993857 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G033082P03AtanSeries.lo) = q11EdgeS005G033082P03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt27 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt28 : (153329418153105916900571382402860256249741918446510171522265905627385021837864175913627074042758463286048055149716080718845740873971014186048259418937839325454292423351139059 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (153329418153105916900571382402860256249741918446510171522265905627385021837864175913627074042758463286048055149716080718845740873971014186048259418937839325454292423351139059 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G033082P03AtanSeries.hi) = q11EdgeS005G033082P03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G033082P03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_264211c30d0acbc2 : q11EdgeS005G033082P03AtanPositive.lo = N3.frac (361367759146016237098827920438593042793134366307532640875240368298673137144018083033230835906127922302544763205791765823603797247356365711887379958364714988845372459585438989) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G033082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a3b462156e04784a : q11EdgeS005G033082P03AtanPositive.hi = N3.frac (1806838795731571239777034354503276987891327171892939075165767059909741887584579609059600528292539036965337375023498116115601932811919063312914616785644223093625265373602309823) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G033082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082P03AtanPositive_exact : atanP q11EdgeS005G033082P03AtanMagnitude = q11EdgeS005G033082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G033082P03AtanMagnitude q11EdgeS005G033082P03AtanReduced q11EdgeS005G033082P03AtanShifted q11EdgeS005G033082P03AtanPositive
    q11EdgeS005G033082P03AtanReduced_exact q11EdgeS005G033082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G033082P03AtanMagnitude = N3.frac (35201914730875482439329) (17790402494487500000000) := by simp only [q11EdgeS005G033082P03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (17790402494487500000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 17790402494487500000000 < (35201914730875482439329 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G033082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G033082P03AtanShifted.lo = N3.frac (766647090764039530228153819700249602352762259093586053700186456440771676960513622323349596277395589051222100160086691749915851721747055254464146285374626673989013681372993857) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0bf7126eb70aa298
  have hBridge24 : q11EdgeS005G033082P03AtanShifted.hi = N3.frac (153329418153105916900571382402860256249741918446510171522265905627385021837864175913627074042758463286048055149716080718845740873971014186048259418937839325454292423351139059) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2eea3d5114999322
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) - (153329418153105916900571382402860256249741918446510171522265905627385021837864175913627074042758463286048055149716080718845740873971014186048259418937839325454292423351139059 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (361367759146016237098827920438593042793134366307532640875240368298673137144018083033230835906127922302544763205791765823603797247356365711887379958364714988845372459585438989 : Int) * 100000000000000000000 * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G033082P03AtanShifted.hi) = N3.frac (361367759146016237098827920438593042793134366307532640875240368298673137144018083033230835906127922302544763205791765823603797247356365711887379958364714988845372459585438989) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (766647090764039530228153819700249602352762259093586053700186456440771676960513622323349596277395589051222100160086691749915851721747055254464146285374626673989013681372993857 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1806838795731571239777034354503276987891327171892939075165767059909741887584579609059600528292539036965337375023498116115601932811919063312914616785644223093625265373602309823 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G033082P03AtanShifted.lo) = N3.frac (1806838795731571239777034354503276987891327171892939075165767059909741887584579609059600528292539036965337375023498116115601932811919063312914616785644223093625265373602309823) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G033082P03AtanPositive.lo = N3.frac (361367759146016237098827920438593042793134366307532640875240368298673137144018083033230835906127922302544763205791765823603797247356365711887379958364714988845372459585438989) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_264211c30d0acbc2
  have hBridge46 : q11EdgeS005G033082P03AtanPositive.hi = N3.frac (1806838795731571239777034354503276987891327171892939075165767059909741887584579609059600528292539036965337375023498116115601932811919063312914616785644223093625265373602309823) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a3b462156e04784a
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (361367759146016237098827920438593042793134366307532640875240368298673137144018083033230835906127922302544763205791765823603797247356365711887379958364714988845372459585438989 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (361367759146016237098827920438593042793134366307532640875240368298673137144018083033230835906127922302544763205791765823603797247356365711887379958364714988845372459585438989 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G033082P03AtanShifted.hi) = q11EdgeS005G033082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (1806838795731571239777034354503276987891327171892939075165767059909741887584579609059600528292539036965337375023498116115601932811919063312914616785644223093625265373602309823 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1806838795731571239777034354503276987891327171892939075165767059909741887584579609059600528292539036965337375023498116115601932811919063312914616785644223093625265373602309823 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G033082P03AtanShifted.lo) = q11EdgeS005G033082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G033082P03AtanValue_exact : atanI q11EdgeS005G033082P03AtanArgument = q11EdgeS005G033082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G033082P03AtanArgument q11EdgeS005G033082P03AtanMagnitude q11EdgeS005G033082P03AtanPositive q11EdgeS005G033082P03AtanValue
    q11EdgeS005G033082P03AtanMagnitude_exact q11EdgeS005G033082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G033082P03AtanArgument = N3.frac (-35201914730875482439329) (17790402494487500000000) := by simp only [q11EdgeS005G033082P03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (17790402494487500000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-35201914730875482439329 : Int) * 1 < (0 : Int) * 17790402494487500000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G033082P03AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G033082P03AtanPositive.lo = N3.frac (361367759146016237098827920438593042793134366307532640875240368298673137144018083033230835906127922302544763205791765823603797247356365711887379958364714988845372459585438989) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_264211c30d0acbc2
  have hBridge10 : q11EdgeS005G033082P03AtanPositive.hi = N3.frac (1806838795731571239777034354503276987891327171892939075165767059909741887584579609059600528292539036965337375023498116115601932811919063312914616785644223093625265373602309823) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a3b462156e04784a
  have hBridge11 : (-q11EdgeS005G033082P03AtanPositive.hi) = N3.frac (-1806838795731571239777034354503276987891327171892939075165767059909741887584579609059600528292539036965337375023498116115601932811919063312914616785644223093625265373602309823) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (1806838795731571239777034354503276987891327171892939075165767059909741887584579609059600528292539036965337375023498116115601932811919063312914616785644223093625265373602309823) (((477313995361328125 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : (-1212599318289 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (-1806838795731571239777034354503276987891327171892939075165767059909741887584579609059600528292539036965337375023498116115601932811919063312914616785644223093625265373602309823 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 405249910303908222926934745601090819429536352372496886417653212957432320612000414450323974264984500228613020813036064194328799878735338118417190025474852110555545639795556352 rfl
  have hInt14 : (-1806838795731571239777034354503276987891327171892939075165767059909741887584579609059600528292539036965337375023498116115601932811919063312914616785644223093625265373602309823 : Int) * 1099511627776 < ((-1212599318289 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1233082088948110783014666697661122556254892991672057040718734116774682644488539200268752706944130530425405764592807751345784437022480301104773738033007835889444454360204443647 rfl
  have hBridge15 : (rdn (-q11EdgeS005G033082P03AtanPositive.hi)) = N3.frac (-1212599318289) 1099511627776 := root129_rdn_cert (-1212599318289 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G033082P03AtanPositive.lo) = N3.frac (-361367759146016237098827920438593042793134366307532640875240368298673137144018083033230835906127922302544763205791765823603797247356365711887379958364714988845372459585438989) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (361367759146016237098827920438593042793134366307532640875240368298673137144018083033230835906127922302544763205791765823603797247356365711887379958364714988845372459585438989) (((95462799072265625 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt18 : ((-1212599318287 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (-361367759146016237098827920438593042793134366307532640875240368298673137144018083033230835906127922302544763205791765823603797247356365711887379958364714988845372459585438989 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 81049984222419744596913704278858865064356369939729323116807306087639420811346965090217364411633854629818315460409923012360167472248477543044888422278472996213203057074241535 rfl
  have hInt19 : (-361367759146016237098827920438593042793134366307532640875240368298673137144018083033230835906127922302544763205791765823603797247356365711887379958364714988845372459585438989 : Int) * 1099511627776 ≤ (-1212599318287 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 246616415627984056591406584373583810072529498869181462310470159858783572208760957853597971830189151500985441620758840095662479907994650301593297189418064603786796942925758464 rfl
  have hBridge20 : (rup (-q11EdgeS005G033082P03AtanPositive.lo)) = N3.frac (-1212599318287) 1099511627776 := root129_rup_cert (-1212599318287 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G033082P03AtanValue.lo = N3.frac (-1212599318289) (1099511627776) := by simp only [q11EdgeS005G033082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G033082P03AtanValue.hi = N3.frac (-1212599318287) (1099511627776) := by simp only [q11EdgeS005G033082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-1212599318289 : Int) * 1099511627776 = (-1212599318289 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G033082P03AtanPositive.hi)) = q11EdgeS005G033082P03AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-1212599318287 : Int) * 1099511627776 = (-1212599318287 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G033082P03AtanPositive.lo)) = q11EdgeS005G033082P03AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G033082P03 : EV := ⟨⟨((261940934589 : Rat) / 549755813888), ((261940934591 : Rat) / 549755813888)⟩, ⟨((-250467678335 : Rat) / 1099511627776), ((-62616919583 : Rat) / 274877906944)⟩, ⟨((-1212599318289 : Rat) / 1099511627776), ((-1212599318287 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G033082P03AtU_exact : edge q11EdgeS005G033082P03U q11EdgeS005G033082Y = q11EdgeS005G033082P03 := by
  refine q11Edge082_exact q11EdgeS005G033082P03U q11EdgeS005G033082Y q11EdgeS005G033082P03LogArgument q11EdgeS005G033082P03AtanArgument q11EdgeS005G033082P03LogValue q11EdgeS005G033082P03AtanValue q11EdgeS005G033082P03
    q11EdgeS005G033082P03LogArgument_exact q11EdgeS005G033082P03AtanArgument_exact q11EdgeS005G033082P03LogValue_exact q11EdgeS005G033082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G033082P03U = N3.frac (-35201914730875482439329) (49532591242099435551250) := by simp only [q11EdgeS005G033082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (49532591242099435551250 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-35201914730875482439329 : Int) * 1 < (0 : Int) * 49532591242099435551250 := by decide +kernel
  have hBridge19 : q11EdgeS005G033082P03U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (39626072993679548441 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 39626072993679548441 ≤ (14232321995590000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G033082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G033082P03LogValue.lo = N3.frac (-250467678335) (549755813888) := by simp only [q11EdgeS005G033082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G033082P03LogValue.hi = N3.frac (-62616919583) (137438953472) := by simp only [q11EdgeS005G033082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-250467678335 : Int) * (1099511627776 : Int) = (-250467678335 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082P03LogValue.lo) = N3.frac (-250467678335) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-62616919583 : Int) * (274877906944 : Int) = (-62616919583 : Int) * 2 * 137438953472 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082P03LogValue.hi) = N3.frac (-62616919583) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G033082P03AtanValue.lo = N3.frac (-1212599318289) (1099511627776) := by simp only [q11EdgeS005G033082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G033082P03AtanValue.hi = N3.frac (-1212599318287) (1099511627776) := by simp only [q11EdgeS005G033082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-62616919583 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-337494826527 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082P03LogValue.hi) - (1 : Rat)) = N3.frac (-337494826527) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (49532591242099435551250 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (13615415006140998020651422842880000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-35201914730875482439329 : Int) * (-337494826527 : Int) * (13615415006140998020651422842880000 : Int) = (11880464105515066836698775657280383 : Int) * 49532591242099435551250 * 274877906944 := by decide +kernel
  have hBridge47 : (q11EdgeS005G033082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082P03LogValue.hi) - (1 : Rat))) = N3.frac (11880464105515066836698775657280383) (13615415006140998020651422842880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (39626072993679548441 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (340385375153524950516285571072 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (14232321995590000000 : Int) * (-1212599318289 : Int) * (340385375153524950516285571072 : Int) = (-134828937105640422377699296875 : Int) * 39626072993679548441 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G033082Y * q11EdgeS005G033082P03AtanValue.lo) = N3.frac (-134828937105640422377699296875) (340385375153524950516285571072) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (13615415006140998020651422842880000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (340385375153524950516285571072 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (13615415006140998020651422842880000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((11880464105515066836698775657280383 : Int) * 340385375153524950516285571072 + (-134828937105640422377699296875 : Int) * 13615415006140998020651422842880000) * (13615415006140998020651422842880000 : Int) = (6487306621289449941590803782280383 : Int) * 13615415006140998020651422842880000 * 340385375153524950516285571072 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G033082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G033082Y * q11EdgeS005G033082P03AtanValue.lo)) = N3.frac (6487306621289449941590803782280383) (13615415006140998020651422842880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-250467678335 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-1349979306111 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082P03LogValue.lo) - (1 : Rat)) = N3.frac (-1349979306111) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (49532591242099435551250 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (54461660024563992082605691371520000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-35201914730875482439329 : Int) * (-1349979306111 : Int) * (54461660024563992082605691371520000 : Int) = (47521856422165873090987729076439519 : Int) * 49532591242099435551250 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G033082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082P03LogValue.lo) - (1 : Rat))) = N3.frac (47521856422165873090987729076439519) (54461660024563992082605691371520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (39626072993679548441 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (340385375153524950516285571072 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (14232321995590000000 : Int) * (-1212599318287 : Int) * (340385375153524950516285571072 : Int) = (-134828937105418042346518203125 : Int) * 39626072993679548441 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G033082Y * q11EdgeS005G033082P03AtanValue.hi) = N3.frac (-134828937105418042346518203125) (340385375153524950516285571072) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (54461660024563992082605691371520000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (340385375153524950516285571072 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (54461660024563992082605691371520000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((47521856422165873090987729076439519 : Int) * 340385375153524950516285571072 + (-134828937105418042346518203125 : Int) * 54461660024563992082605691371520000) * (54461660024563992082605691371520000 : Int) = (25949226485298986315544816576439519 : Int) * 54461660024563992082605691371520000 * 340385375153524950516285571072 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G033082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G033082Y * q11EdgeS005G033082P03AtanValue.hi)) = N3.frac (25949226485298986315544816576439519) (54461660024563992082605691371520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (13615415006140998020651422842880000 : Nat) := by decide +kernel
  have hInt79 : (523881869178 : Int) * 13615415006140998020651422842880000 ≤ (6487306621289449941590803782280383 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (6487306621289449941590803782280383 : Int) * 1099511627776 < ((523881869178 : Int)+1) * 13615415006140998020651422842880000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G033082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G033082Y * q11EdgeS005G033082P03AtanValue.lo))) = N3.frac (523881869178) 1099511627776 := root129_rdn_cert (523881869178 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (54461660024563992082605691371520000 : Nat) := by decide +kernel
  have hInt83 : ((523881869182 : Int)-1) * 54461660024563992082605691371520000 < (25949226485298986315544816576439519 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (25949226485298986315544816576439519 : Int) * 1099511627776 ≤ (523881869182 : Int) * 54461660024563992082605691371520000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G033082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G033082Y * q11EdgeS005G033082P03AtanValue.hi))) = N3.frac (523881869182) 1099511627776 := root129_rup_cert (523881869182 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G033082P03.g.lo = N3.frac (261940934589) (549755813888) := by simp only [q11EdgeS005G033082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (523881869178 : Int) * 549755813888 = (261940934589 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G033082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G033082Y * q11EdgeS005G033082P03AtanValue.lo))) = q11EdgeS005G033082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G033082P03.g.hi = N3.frac (261940934591) (549755813888) := by simp only [q11EdgeS005G033082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (523881869182 : Int) * 549755813888 = (261940934591 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G033082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G033082Y * q11EdgeS005G033082P03AtanValue.hi))) = q11EdgeS005G033082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G033082P03.l.lo = N3.frac (-250467678335) (1099511627776) := by simp only [q11EdgeS005G033082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-250467678335 : Int) * 1099511627776 = (-250467678335 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082P03LogValue.lo) = q11EdgeS005G033082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G033082P03.l.hi = N3.frac (-62616919583) (274877906944) := by simp only [q11EdgeS005G033082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-62616919583 : Int) * 274877906944 = (-62616919583 : Int) * 274877906944 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082P03LogValue.hi) = q11EdgeS005G033082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G033082P03.a.lo = N3.frac (-1212599318289) (1099511627776) := by simp only [q11EdgeS005G033082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-1212599318289 : Int) * 1099511627776 = (-1212599318289 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G033082P03AtanValue.lo = q11EdgeS005G033082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G033082P03.a.hi = N3.frac (-1212599318287) (1099511627776) := by simp only [q11EdgeS005G033082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-1212599318287 : Int) * 1099511627776 = (-1212599318287 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G033082P03AtanValue.hi = q11EdgeS005G033082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G033082P03_exact : edge (q11EdgeS005G033082X - pinnedEdge 3) q11EdgeS005G033082Y = q11EdgeS005G033082P03 := by
  rw [q11EdgeS005G033082P03U_exact]
  exact q11EdgeS005G033082P03AtU_exact

end Li2Lean.P0.Q11Data
end
